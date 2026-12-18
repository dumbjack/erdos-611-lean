# `erdos-611-lean` — Lean 4 Formalization of Erdős Problem #611 (JSP-000496)

**Contribution and AI disclosure**

洪浩淼 (Hong Haomiao) (GitHub: dumbjack) helped design the automation workflow and serves as project maintainer. AI agents generated the new mathematical reasoning and Lean proofs for this project. The maintainer claims no personal authorship of the mathematical arguments or proof code. Credit for prior results and formalizations belongs to the cited authors. Verification used automated tools. No independent human mathematical review is claimed.


> **Status: `UNCONDITIONAL_CLOSURE` (public release; independent third-party audit welcome).**
> All three JSP-000496 root targets are unconditionally closed by `JSP496.erdos_611_all_targets` in `src/JSP496/R03_Closure.lean`. The Palomar submission uses Lean `4.36.0` and the pinned Mathlib version below; see Verification & Caveats for the separate historical audit.

## Main Theorems (`src/JSP496/R03_Closure.lean`)

```lean
theorem JSP496.erdos_611_all_targets :
    PartIAnswer ∧ StrongPartITarget ∧ PartIITarget
```

Exports in namespace `JSP496`:

- `R01_strong : StrongPartITarget` — for every `0 < c < 1`, there exists `δ > 0` such that every sufficiently large `n` admits a graph `G : SimpleGraph (Fin n)` with all maximal cliques of size `≥ c * n` and `δ * n ≤ G.cliqueTransversalNumber`.
- `R01_neg : PartIAnswer` — disproof (`¬ OriginalPartI`) of the original `erdos_611.parts.i` universal statement.
- `R02_theta : PartIITarget` — for every `0 < c < 1`, `(fun n ↦ (cliqueThreshold c n : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ))`.
- `partI_matches_upstream` (`rfl`) — definitional equality between `OriginalPartI` and the upstream `erdos_611.parts.i` statement.
- `partII_matches_upstream` (`rfl`) — definitional equality between `PartIITarget` and the upstream `erdos_611.parts.ii` statement instantiated with `fun _ n ↦ (n : ℝ)`.

The target contract in `src/JSP496/Targets.lean` reuses the definitions `AllMaximalCliquesAtLeast` and `cliqueThreshold` and the statements `erdos_611.parts.i` and `erdos_611.parts.ii` from `upstream_ref/611.lean` (SHA-256 `2145e07edc51ae0ef7466b0e5635620240f11d51bd47af7f10a2beb56f6fe566`). The separate already-solved Bollobás–Erdős variants (`erdos_611.variants.bollobas_erdos` and `bollobas_erdos_sharp`) are not part of the JSP-000496 target set.

## Repository Contents

This repository contains **source only** (no compiled `.olean` artifacts) for the transitive import closure of `JSP496.R03_Closure` (35 Lean modules), plus the separate `src/JSP496/Challenge.lean` statement module and `comparator.json` for Palomar. The following size and line counts describe the historical pre-port snapshot, not the migrated sources.

| Namespace | `.lean` Files | Size (B) | Lines | Lean Flags | Role |
| --- | ---: | ---: | ---: | --- | --- |
| `src/FormalConjecturesForMathlib` | 1 | 3,533 | 82 | default (`module`) | Upstream `SimpleGraph.cliqueSizes` / `cliqueTransversalNumber` (`Clique.lean`) |
| `src/OAI` | 3 | 14,640 | 378 | `-DrelaxedAutoImplicit=false` | `OAI.Combinatorics.GraphThreshold.{Model,Basic,FiniteProbability}` |
| `src/JSP496` | 31 | 680,176 | 12,939 | `-DrelaxedAutoImplicit=false` | Target contract (`Targets`), combinatorics/probability helpers, `S01–S07`, `G01–G04`, `P03`, `I01–I04`, `O01–O04`, `T02–T04`, `T06`, `R03_Closure` |
| **Total** | **35** | **698,349** | **13,399** | | |

- **Omitted unused files** (present in the original working tree outside the `JSP496.R03_Closure` transitive closure): `JSP496.Audit`, `OAI.Combinatorics.GraphThreshold.BernoulliCoupling`, and `OAI.Combinatorics.ProgressionColoring.FiniteProbability`.
- **Pinned upstream dependencies:**
  - **Lean toolchain:** `leanprover/lean4:v4.36.0` (`lean-toolchain`).
  - **`mathlib4`:** commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (full transitive package pins in `lake-manifest.json`; do not run `lake update`).
  - **`google-deepmind/formal-conjectures`:** commit `2c4d229408b25c2df6e2ac43e42d3b95bfbf8d8a` (`upstream_ref/611.lean` and `src/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Clique.lean`).
  - **`openai/math`:** commit `d8a83e95f2784780115951f4e26343f0de305676` (`lean/` subtree; 3 files vendored under `src/OAI/`).
- **Historical audit scripts & manifest (Lean 4.34.1, not the current Palomar reproduction path):**
  - `reproduce.sh` — pre-port end-to-end toolchain check, build, and audit; retained for reproducibility of the historical evidence. Use the pinned Lake commands below for the current submission.
  - `scripts/audit.py` — transitive closure check, artifact freshness/log check, comment/string-stripped forbidden-token scan, upstream `611.lean` SHA-256 verification, `SHA256SUMS.txt` check, kernel constant-kind scan (`axiomInfo`/`opaqueInfo`/`quotInfo`/`isUnsafe`), transitive `Lean.collectAxioms` check on every public theorem, and optional `--run-leanchecker` / `--leanchecker-all` / `--fresh`.
  - `SHA256SUMS.txt` — historical SHA-256 digests for **43** pre-port files (`35` `.lean` sources, `3` `upstream_ref/` files, `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `reproduce.sh`, `scripts/audit.py`).
- **Historical evidence (`evidence/`, pre-port snapshot):**
  - `audit_r03.log` — full `audit.py` run captured on the original workspace build (`AUDIT PASS in 56.1s`).
  - `leanchecker_35.log` — standalone per-module `leanchecker` replay across all 35 closure modules (`35/35 OK`, `418s` cumulative wall time, `FAIL=0`).
  - `axioms.log` — direct `#print axioms` output for all 6 exported root declarations in `JSP496.R03_Closure`.

## Reproducing the Palomar Submission (Lean 4.36.0)

The module-system port was completed in commit [`4b4acc11cbdd22a9d9e836a8faaa6de08376dd59`](https://github.com/dumbjack/erdos-611-lean/commit/4b4acc11cbdd22a9d9e836a8faaa6de08376dd59). The repository's current `lean-toolchain` and `lake-manifest.json` pin Lean **4.36.0** and Mathlib **`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`**, respectively.

From the root of a checkout of the submitted commit, with Git and elan installed:

```bash
elan toolchain install leanprover/lean4:v4.36.0
lean --version
lake exe cache get
lake build +JSP496.Challenge +JSP496.R03_Closure
```

Keep the checked-in `lake-manifest.json` unchanged (do not run `lake update`). The Palomar Comparator uses `comparator.json` to compare `JSP496.Challenge` against `JSP496.R03_Closure` for the four selected declarations. The Palomar Preflight workflow runs on pushes to the `palomar` branch.

### Replaying the historical Lean 4.34.1 audit

For the older local audit only, check out [`67f68ccdc2b2159f9264d92d336973ddb064b09c`](https://github.com/dumbjack/erdos-611-lean/commit/67f68ccdc2b2159f9264d92d336973ddb064b09c) in a separate checkout. Its Lean toolchain is `leanprover/lean4:v4.34.1` (commit `5045d0056413266e57c625dcd7c365b10e377c52`), and its Mathlib pin is `d13f23b723b8a846827a245b89c10fc7d3f11612`. The archived `reproduce.sh`, `scripts/audit.py`, and `SHA256SUMS.txt` are associated with that pre-port source snapshot and should not be applied unchanged to the current 4.36.0 submission.

```bash
# Run this only in the separate historical checkout.
RUN_LC=1 ./reproduce.sh
# Or use the matching prebuilt mathlib package directory:
MATHLIB_PKGS=/path/to/4.34.1/.lake/packages RUN_AUDIT=1 ./reproduce.sh /tmp/erdos611_build
```

## Verification & Caveats

- **Ported Palomar submission:** Palomar Preflight passed on commit [`b5fb65542dc63b6bfa700b97077ec71349e6de55`](https://github.com/dumbjack/erdos-611-lean/commit/b5fb65542dc63b6bfa700b97077ec71349e6de55) using Lean 4.36.0 and the Mathlib pin above ([workflow run 49833517244](https://github.com/dumbjack/erdos-611-lean/actions/runs/49833517244)). This is distinct from the historical local audit below.
- **Historical audit scope:** The following local audit measurements apply to the pre-port source snapshot recorded in commit `67f68ccdc2b2159f9264d92d336973ddb064b09c` with Lean 4.34.1 and its matching Mathlib pin. They are not a re-run of that audit on the ported repository.
- **Packaged clean fast-path build & audit (2026-12-16 CST, Apple Silicon Mac, prebuilt `mathlib4`):** `MATHLIB_PKGS=... RUN_AUDIT=1 RUN_LC=0 ./reproduce.sh /tmp/erdos611_repro` compiled all **35/35** closure modules from scratch with exit code `0` (`194.7s` serial sum; max single module `31.7s` on `JSP496.O01_OuterParams`, `26.3s` on `JSP496.I04_InnerPin`; `missing=0`, `stale=0`), then passed `scripts/audit.py` (`AUDIT PASS in 54.6s`):
  - **Logs:** `nonempty_logs=2` (`JSP496.G01_Placements`, `299 B`; `JSP496.I04_InnerPin`, `598 B`), both containing solely harmless `Try this: ring_nf` hints. (The earlier workspace log `evidence/audit_r03.log` also recorded 4 benign `nice: setpriority: Operation not permitted` lines of `43 B` each from an initial wrapper script.)
  - **Integrity & forbidden-token scans:** `SHA256SUMS.txt` `43/43` verified (`bad=0`); upstream `611.lean` SHA-256 matched (`2145e07edc51ae0ef7466b0e5635620240f11d51bd47af7f10a2beb56f6fe566`); `0` hits for `sorry|sorryAx|admit|axiom|native_decide|implemented_by|extern|unsafe|partial|trustCompiler` both after stripping comments/strings and in raw `grep` across all 35 files under `src/`.
  - **Kernel & axiom audit:** `LOADED_LOCAL_MODULES=35/35`, `LOCAL_CONSTANTS=1662`, `SUSPICIOUS=0`, `TOTAL_AUDITED_PUB_THMS=419`, `BAD=0`, `MISSING_ROOTS=0`. All 6 exported root theorems (`R01_neg`, `R01_strong`, `R02_theta`, `erdos_611_all_targets`, `partI_matches_upstream`, `partII_matches_upstream`) depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Standalone `leanchecker` replay (per-module, without `--fresh`):** Passed on all **35/35** closure modules (`FAIL=0`, `418s` cumulative wall time; see `evidence/leanchecker_35.log`).
- **Historical audit caveats (pre-port):**
  - `leanchecker --fresh` (which additionally replays `mathlib4` and Lean core `.olean`s) has **not** been executed.
  - A full blank-machine run of the `lake exe cache get && lake build JSP496.R03_Closure` branch (without `MATHLIB_PKGS`) has **not** been executed; only the `MATHLIB_PKGS` fast path and `lakefile.toml`/`lake-manifest.json` pinning were checked locally.
  - No independent human review of statement equivalence is claimed. The Palomar Comparator checks the submitted Challenge declarations against the corresponding Solution declarations; this is not a human review of their equivalence to the informal problem.

## Acknowledgments & Upstream Licenses

- **Originating problem & mathematical proof sources:** Erdős, Gallai, and Tuza (1992, *Discrete Math.* 279–289); Erdős (1994, 1999) ([erdosproblems.com/611](https://www.erdosproblems.com/611)); cited work of `21ybv` and Fischer et al.; and Cinna Davis’s informal proofs from [itsdavis.com](https://itsdavis.com/) ([solved-conjectures / erdos-611-clique-transversals](https://github.com/1337isnot1337/solved-conjectures/tree/dadaaae8c4a91f953740c790566281c5850c27d4/results/erdos-611-clique-transversals): [counterexamples](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-611-clique-transversals/LINEAR-TRANSVERSALS.md), [threshold](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-611-clique-transversals/THRESHOLD.md)).
- **`google-deepmind/formal-conjectures`:** Copyright The Formal Conjectures Authors, Apache-2.0 (see `upstream_ref/FC_LICENSE`).
- **`openai/math`:** Apache-2.0 (see `upstream_ref/OAI_LICENSE`).
- **`leanprover-community/mathlib4`:** Apache-2.0.
- **Original proof files in this repository:** Apache-2.0 (see `LICENSE`).
