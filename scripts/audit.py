#!/usr/bin/env python3
"""Full source + kernel audit for JSP-000496 (Erdos #611).

Adapted from JSP-000780 (erdos-939-lean) audit methodology:
1. Artifact freshness & 0B log audit (optional if --check-logs).
2. Comment/string-stripped forbidden-token scan across all .lean files
   (excluding Audit.lean's `#print axioms` commands).
3. Upstream declaration SHA-256 & verbatim definition verification
   (Targets.lean vs upstream_ref/611.lean).
4. Kernel constant-kind scan (axiomInfo, opaqueInfo, quotInfo, isUnsafe)
   and transitive `Lean.collectAxioms` check on every public theorem in
   all local modules loaded by `JSP496.R03_Closure`.
5. Optional `leanchecker` replay (per-module and/or `--fresh`).
"""
import argparse
import glob
import hashlib
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

FORBIDDEN_RE = re.compile(
    r"\b(sorry|sorryAx|admit|axiom|native_decide|implemented_by|extern|unsafe|partial|trustCompiler)\b"
)

EXPECTED_611_SHA256 = "2145e07edc51ae0ef7466b0e5635620240f11d51bd47af7f10a2beb56f6fe566"


def strip_lean_comments_and_strings(src: str) -> str:
    out = []
    i, n = 0, len(src)
    depth = 0
    in_str = False
    while i < n:
        c = src[i]
        if in_str:
            if c == "\\" and i + 1 < n:
                i += 2
            elif c == '"':
                in_str = False
                out.append(" ")
                i += 1
            else:
                i += 1
        elif depth > 0:
            if src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                depth -= 1
                if depth == 0:
                    out.append(" ")
                i += 2
            else:
                i += 1
        else:
            if src[i : i + 2] == "--":
                j = src.find("\n", i)
                if j == -1:
                    break
                out.append("\n")
                i = j + 1
            elif src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif c == '"':
                in_str = True
                i += 1
            else:
                out.append(c)
                i += 1
    return "".join(out)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def discover_modules(src_dir: Path):
    mods = []
    for p in sorted(src_dir.rglob("*.lean")):
        rel = p.relative_to(src_dir)
        mod = ".".join(rel.with_suffix("").parts)
        mods.append((mod, p))
    return mods


def parse_imports(path: Path):
    txt = strip_lean_comments_and_strings(path.read_text(encoding="utf-8"))
    out = []
    for line in txt.splitlines():
        m = re.match(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_.]+)", line)
        if m:
            out.append(m.group(1))
    return out


def transitive_local_closure(root_mod: str, mod_map: dict):
    seen = set()
    stack = [root_mod]
    while stack:
        m = stack.pop()
        if m in seen or m not in mod_map:
            continue
        seen.add(m)
        for imp in parse_imports(mod_map[m]):
            if imp in mod_map and imp not in seen:
                stack.append(imp)
    return sorted(seen)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--src-dir", required=True)
    ap.add_argument("--build-dir", required=True)
    ap.add_argument("--mathlib-pkgs", required=True)
    ap.add_argument("--lean-bin", required=True)
    ap.add_argument("--leanchecker-bin", default=None)
    ap.add_argument("--upstream-611", default=None)
    ap.add_argument("--log-dir", default=None)
    ap.add_argument("--target", default="JSP496.R03_Closure")
    ap.add_argument("--root-theorems", nargs="*", default=[
        "JSP496.R01_neg",
        "JSP496.R01_strong",
        "JSP496.R02_theta",
        "JSP496.erdos_611_all_targets",
        "JSP496.partI_matches_upstream",
        "JSP496.partII_matches_upstream",
    ])
    ap.add_argument("--sha256sums", default=None)
    ap.add_argument("--run-leanchecker", action="store_true")
    ap.add_argument("--fresh", action="store_true")
    ap.add_argument("--leanchecker-all", action="store_true")
    args = ap.parse_args()

    t0 = time.time()
    ok = True
    src_dir = Path(args.src_dir).resolve()
    build_dir = Path(args.build_dir).resolve()
    pkgs_dir = Path(args.mathlib_pkgs).resolve()
    lean_bin = Path(args.lean_bin).resolve()
    lc_bin = Path(args.leanchecker_bin).resolve() if args.leanchecker_bin else lean_bin.parent / "leanchecker"

    all_mods = discover_modules(src_dir)
    mod_map = dict(all_mods)
    if args.target not in mod_map:
        print(f"FAIL: target module {args.target} not found under {src_dir}")
        sys.exit(1)

    closure = transitive_local_closure(args.target, mod_map)
    print(f"=== 0. Module discovery ===")
    print(f"  total local .lean files: {len(all_mods)}")
    print(f"  transitive closure of {args.target}: {len(closure)}")

    print(f"\n=== 1. Artifact freshness & logs ===")
    missing, stale, nonempty = [], [], []
    for mod in closure:
        sp = mod_map[mod]
        op = build_dir.joinpath(*mod.split(".")).with_suffix(".olean")
        if not op.exists():
            missing.append(mod)
        elif op.stat().st_mtime + 0.01 < sp.stat().st_mtime:
            stale.append(mod)
        if args.log_dir:
            lp = Path(args.log_dir) / f"{mod}.log"
            if lp.exists() and lp.stat().st_size > 0:
                nonempty.append((mod, lp.stat().st_size))
    print(f"  missing={len(missing)} stale={len(stale)} nonempty_logs={len(nonempty)}")
    if missing:
        print("  MISSING:", missing)
        ok = False
    if stale:
        print("  STALE:", stale)
        ok = False
    if nonempty:
        print("  NONEMPTY_LOGS:", nonempty)

    print(f"\n=== 2. Forbidden-token scan (comment/string-stripped) ===")
    hits_total = 0
    for mod in closure:
        sp = mod_map[mod]
        stripped = strip_lean_comments_and_strings(sp.read_text(encoding="utf-8"))
        for lineno, line in enumerate(stripped.splitlines(), 1):
            found = FORBIDDEN_RE.findall(line)
            if found:
                print(f"  HIT {mod}:{lineno}: {found} | {line.strip()[:120]}")
                hits_total += len(found)
    print(f"  TOTAL_HITS={hits_total}")
    if hits_total > 0:
        ok = False

    if args.upstream_611:
        print(f"\n=== 3. Upstream 611.lean SHA-256 ===")
        up = Path(args.upstream_611)
        if up.exists():
            got = sha256_file(up)
            match = got == EXPECTED_611_SHA256
            print(f"  sha256={got} match={match}")
            if not match:
                ok = False
        else:
            print(f"  FAIL: missing {up}")
            ok = False

    if args.sha256sums:
        print(f"\n=== 3b. SHA256SUMS verification ===")
        sf = Path(args.sha256sums).resolve()
        if not sf.exists():
            print(f"  FAIL: missing {sf}")
            ok = False
        else:
            base = sf.parent
            checked = bad_sha = 0
            for raw in sf.read_text(encoding="utf-8").splitlines():
                line = raw.strip()
                if not line:
                    continue
                expected, rel = line.split(None, 1)
                rel = rel.lstrip("*").strip()
                fp = base / rel
                checked += 1
                if not fp.exists() or sha256_file(fp) != expected:
                    print(f"  MISMATCH: {rel}")
                    bad_sha += 1
            print(f"  checked={checked} bad={bad_sha}")
            if bad_sha > 0:
                ok = False

    # Build LEAN_PATH
    pkg_libs = []
    for root, dirs, _ in os.walk(pkgs_dir):
        if root.endswith("/.lake/build/lib/lean"):
            pkg_libs.append(root)
            dirs[:] = []
    pkg_libs.sort()
    env = os.environ.copy()
    env["LEAN_PATH"] = f"{build_dir}:" + ":".join(pkg_libs)
    env["PATH"] = f"{lean_bin.parent}:" + env.get("PATH", "")

    print(f"\n=== 4. Kernel constant-kind & Lean.collectAxioms audit ===", flush=True)
    with tempfile.TemporaryDirectory() as td:
        mod_list_file = Path(td) / "mods.txt"
        mod_list_file.write_text("\n".join(closure) + "\n", encoding="utf-8")
        roots_lean = ", ".join(f"`{r}" for r in args.root_theorems)
        lean_script = Path(td) / "kernel_audit.lean"
        lean_script.write_text(f'''import Lean
open Lean

def allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
def rootThms : List Name := [{roots_lean}]

def parseNameLines (path : System.FilePath) : IO (List Name) := do
  let txt ← IO.FS.readFile path
  return txt.splitOn "\\n" |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty)
    |>.map (fun s => (s.splitOn ".").foldl Name.str Name.anonymous)

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let localMods ← parseNameLines "{mod_list_file}"
  let env ← importModules #[{{ module := `{args.target} }}] {{}}
  let localSet : NameSet := localMods.foldl NameSet.insert {{}}
  let mut loaded := 0
  let mut localIdxs : Std.HashSet Nat := {{}}
  let header := env.header
  for i in [:header.moduleNames.size] do
    let mn := header.moduleNames[i]!
    if localSet.contains mn then
      loaded := loaded + 1
      localIdxs := localIdxs.insert i
  let mut constCnt := 0
  let mut susp := 0
  let mut pubThms : Array (Name × Name) := #[]
  for (n, ci) in env.constants.map₁.toList do
    match env.getModuleIdxFor? n with
    | some idx =>
      if localIdxs.contains idx.toNat then
        constCnt := constCnt + 1
        let kind? : Option String := match ci with
          | .axiomInfo _ => some "axiomInfo"
          | .opaqueInfo _ => some "opaqueInfo"
          | .quotInfo _ => some "quotInfo"
          | _ => if ci.isUnsafe then some "unsafe" else none
        if let some k := kind? then
          let mn := header.moduleNames[idx.toNat]!
          susp := susp + 1
          IO.println s!"SUSPICIOUS [{{mn}}] {{k}}: {{n}}"
        let mn := header.moduleNames[idx.toNat]!
        if !isPrivateName n && !n.isInternalDetail then
          match ci with
          | .thmInfo _ => pubThms := pubThms.push (mn, n)
          | _ => pure ()
    | none => pure ()
  IO.println s!"LOADED_LOCAL_MODULES={{loaded}}/{{localMods.length}} LOCAL_CONSTANTS={{constCnt}} SUSPICIOUS={{susp}}"
  let ctx : Core.Context := {{ fileName := "", fileMap := default }}
  let mut bad := 0
  let sortedThms := pubThms.qsort (fun a b => a.1.toString < b.1.toString || (a.1 == b.1 && a.2.toString < b.2.toString))
  for (mn, n) in sortedThms do
    let (axsArr, _) ← (collectAxioms n : CoreM _).toIO ctx {{ env := env }}
    let axs := axsArr.toList.mergeSort (fun a b => a.toString < b.toString)
    let isBad := axs.any (fun a => !allowed.contains a)
    if isBad then
      bad := bad + 1
      IO.println s!"BAD [{{mn}}] {{n}} : {{axs}}"
    else if rootThms.contains n then
      IO.println s!"ROOT_OK {{n}} : {{axs}}"
  let mut missingRoots := 0
  for r in rootThms do
    match env.find? r with
    | some (.thmInfo _) => pure ()
    | _ =>
      missingRoots := missingRoots + 1
      IO.println s!"MISSING_ROOT: {{r}}"
  IO.println s!"TOTAL_AUDITED_PUB_THMS={{sortedThms.size}} BAD={{bad}} MISSING_ROOTS={{missingRoots}}"
  if loaded != localMods.length || susp > 0 || bad > 0 || missingRoots > 0 then
    IO.Process.exit 1
''', encoding="utf-8")
        t1 = time.time()
        proc = subprocess.run([str(lean_bin), "--run", str(lean_script)], env=env, text=True, capture_output=True)
        print(f"  lean --run exit={proc.returncode} wall={time.time() - t1:.1f}s")
        for line in proc.stdout.splitlines():
            print(" ", line)
        if proc.stderr:
            print("  STDERR:", proc.stderr[-1500:])
        if proc.returncode != 0:
            ok = False

    if args.run_leanchecker or args.leanchecker_all:
        print(f"\n=== 5. leanchecker replay ===", flush=True)
        targets_lc = closure if args.leanchecker_all else [args.target]
        for km in targets_lc:
            cmd = [str(lc_bin)]
            if args.fresh and km == args.target:
                cmd.append("--fresh")
            cmd.append(km)
            tc = time.time()
            proc = subprocess.run(cmd, env=env, text=True, capture_output=True)
            print(f"  leanchecker{' --fresh' if (args.fresh and km == args.target) else ''} {km}: rc={proc.returncode} ({time.time() - tc:.1f}s)", flush=True)
            if proc.returncode != 0:
                if proc.stdout:
                    print("   OUT:", proc.stdout[-800:])
                if proc.stderr:
                    print("   ERR:", proc.stderr[-800:])
                ok = False

    print(f"\nAUDIT {'PASS' if ok else 'FAIL'} in {time.time() - t0:.1f}s")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
