#!/usr/bin/env bash
set -euo pipefail

# Reproducible build and audit for JSP-000496 (Erdos #611).
#
# Usage:
#   ./reproduce.sh [BUILD_DIR]
#
# Environment overrides:
#   MATHLIB_PKGS  Path to prebuilt mathlib .lake/packages directory (pinned to
#                 mathlib4 rev d13f23b723b8a846827a245b89c10fc7d3f11612). When
#                 set, skips `lake exe cache get`.
#   RUN_AUDIT     Set to 0 to skip scripts/audit.py (default: 1).
#   RUN_LC        Set to 1 to run `leanchecker` on every module in the closure,
#                 or 2 to also pass `--fresh` on `JSP496.R03_Closure` (default: 0).

REPO="$(cd "$(dirname "$0")" && pwd)"
OUT="${1:-$REPO/build}"
mkdir -p "$OUT"
OUT="$(cd "$OUT" && pwd)"

EXPECTED_COMMIT="5045d0056413266e57c625dcd7c365b10e377c52"
RUN_AUDIT="${RUN_AUDIT:-1}"
RUN_LC="${RUN_LC:-0}"

if command -v elan >/dev/null 2>&1; then
  if ! (cd "$REPO" && lean --version 2>/dev/null | grep -qF "$EXPECTED_COMMIT"); then
    echo "Installing leanprover/lean4:v4.34.1 via elan..."
    elan toolchain install leanprover/lean4:v4.34.1
  fi
  LEAN_BIN="$(cd "$REPO" && elan which lean)"
  export PATH="$(dirname "$LEAN_BIN"):$PATH"
elif command -v lean >/dev/null 2>&1 && lean --version | grep -qF "$EXPECTED_COMMIT"; then
  LEAN_BIN="$(command -v lean)"
else
  echo "ERROR: Lean 4.34.1 (commit $EXPECTED_COMMIT) not found in PATH and elan is unavailable." >&2
  exit 1
fi

if [[ -n "${MATHLIB_PKGS:-}" ]]; then
  echo "Using prebuilt MATHLIB_PKGS=$MATHLIB_PKGS"
  PKG_PATH="$(find "$MATHLIB_PKGS" -maxdepth 5 -type d -path '*/.lake/build/lib/lean' | sort | paste -sd: -)"
  export LEAN_PATH="$OUT/lib:$PKG_PATH"
  mkdir -p "$OUT/lib" "$OUT/logs"
  python3 - "$REPO/src" "$OUT/lib" "$OUT/logs" "$LEAN_BIN" << 'PY'
import os, re, subprocess, sys, time
from pathlib import Path

src_dir, lib_dir, log_dir, lean_bin = map(Path, sys.argv[1:5])
mods = {}
for p in sorted(src_dir.rglob("*.lean")):
    mod = ".".join(p.relative_to(src_dir).with_suffix("").parts)
    if mod == "JSP496.Audit":
        continue
    mods[mod] = p

deps = {}
for mod, p in mods.items():
    d = []
    for line in p.read_text(encoding="utf-8").splitlines():
        m = re.match(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_.]+)", line)
        if m and m.group(1) in mods:
            d.append(m.group(1))
    deps[mod] = d

order, visited = [], set()
def dfs(m):
    if m in visited:
        return
    visited.add(m)
    for d in deps[m]:
        dfs(d)
    order.append(m)

dfs("JSP496.R03_Closure")
for idx, m in enumerate(order, 1):
    sp = mods[m]
    op = lib_dir.joinpath(*m.split(".")).with_suffix(".olean")
    op.parent.mkdir(parents=True, exist_ok=True)
    lp = log_dir / f"{m}.log"
    t0 = time.time()
    cmd = [str(lean_bin), "-R", str(src_dir), "-o", str(op), str(sp)]
    if not m.startswith("FormalConjecturesForMathlib."):
        cmd.insert(1, "-DrelaxedAutoImplicit=false")
    with open(lp, "w", encoding="utf-8") as lf:
        rc = subprocess.call(cmd, stdout=lf, stderr=subprocess.STDOUT)
    dt = time.time() - t0
    print(f"[{idx:02d}/{len(order):02d}] rc={rc} {m} ({dt:.1f}s)", flush=True)
    if rc != 0:
        sys.stdout.write(lp.read_text(encoding="utf-8"))
        sys.exit(rc)
PY
  BUILD_LIB="$OUT/lib"
  BUILD_LOGS="$OUT/logs"
else
  (
    cd "$REPO"
    echo "Fetching precompiled Mathlib cache..."
    lake exe cache get
    echo "Building JSP496.R03_Closure via lake..."
    lake build JSP496.R03_Closure
  )
  MATHLIB_PKGS="$REPO/.lake/packages"
  BUILD_LIB="$REPO/.lake/build/lib/lean"
  BUILD_LOGS=""
fi

if [[ "$RUN_AUDIT" == "1" ]]; then
  AUDIT_ARGS=(
    --src-dir "$REPO/src"
    --build-dir "$BUILD_LIB"
    --mathlib-pkgs "$MATHLIB_PKGS"
    --lean-bin "$LEAN_BIN"
    --upstream-611 "$REPO/upstream_ref/611.lean"
    --target JSP496.R03_Closure
  )
  if [[ -n "$BUILD_LOGS" ]]; then
    AUDIT_ARGS+=(--log-dir "$BUILD_LOGS")
  fi
  if [[ -f "$REPO/SHA256SUMS.txt" ]]; then
    AUDIT_ARGS+=(--sha256sums "$REPO/SHA256SUMS.txt")
  fi
  if [[ "$RUN_LC" == "1" ]]; then
    AUDIT_ARGS+=(--leanchecker-all)
  elif [[ "$RUN_LC" == "2" ]]; then
    AUDIT_ARGS+=(--leanchecker-all --fresh)
  fi
  python3 "$REPO/scripts/audit.py" "${AUDIT_ARGS[@]}"
fi
