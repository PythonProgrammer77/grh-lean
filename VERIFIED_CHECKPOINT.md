# GRH verified checkpoint

Download `GRH_verified_checkpoint.tar.gz` from the root of this branch.
All paths in the instructions below refer to that extracted package. The
same proof sources are also available for browsing under `grh-compact/src/`.
The archived package includes its own checksum manifest.

This is the source of the compact Lean proof at local revision
`412ffc7acc259da78f8277258b981fe2137c5132`. All 794 Lean files under
`src/` match the isolated build. The upstream compact baseline is
`72fead102f663d5c7a407964a13dc0cf9d977207`. The proof is Levent Alpöge’s,
with Claude. The upstream compact Lean text and documentation were written by
Claude. The two local proof changes were made with Codex. See `LICENSE`,
`NOTICE`, `ATTRIBUTION.md`, `REFERENCES.md` and `UPSTREAM_README.md`.

## Reproduce from the source archive

Use Bash on Ubuntu with Git, Python 3, Elan, network access and sufficient
space for the Lean toolchain and pinned dependencies. From the folder
containing the archive, run the following in a fresh extraction directory.

```bash
set -euo pipefail
tar -xzf GRH_verified_checkpoint.tar.gz
cd GRH_verified_checkpoint
sha256sum --check --quiet verification/SHA256SUMS
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=2
elan toolchain install "$(cat lean-toolchain)"
lean --version
lake exe cache get
python3 - <<'PY'
from pathlib import Path
import json, subprocess
lock = json.loads(Path("lake-manifest.json").read_text())
for pkg in lock["packages"]:
    dep = Path(lock["packagesDir"]) / pkg["name"]
    actual = subprocess.check_output(["git", "-C", str(dep), "rev-parse", "HEAD"], text=True).strip()
    assert actual == pkg["rev"], (pkg["name"], actual, pkg["rev"])
print("All dependency revisions match the lockfile.")
PY
free -h
ps -C lake,lean -o pid,ppid,etime,rss,comm || true
nice -n 10 lake --fail-fast build
lake env lean scripts/CheckTypes.lean | tee /tmp/GRH-checkpoint-types.log
lake env lean scripts/PrintAxioms.lean | tee /tmp/GRH-checkpoint-axioms.log
cmp verification/checkpoint/types.log /tmp/GRH-checkpoint-types.log
cmp verification/checkpoint/axioms.log /tmp/GRH-checkpoint-axioms.log
python3 scripts/count_source.py
```

The build uses Lean 4.35.0 and Mathlib at
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The Mathlib cache supplies
external dependency artifacts. Lake builds the first-party proof from source.

## Statements and checks

`src/Main.lean` exports `riemannHypothesis`, `riemannZeta_eq_zero_re`,
`LFunction_ne_zero_of_half_lt_re`, `LFunction_eq_zero_re` and
`LFunction_eq_zero_re_of_isPrimitive`. Their exact types refer to
`src/Statements.lean` and Mathlib’s `RiemannHypothesis`. Both first-party
statement files are byte-identical to the baseline.

The original and modified proofs each completed a clean build. The modified
proof completed all 9,843 Lake jobs in a directory containing only the compact
edition and its pinned external dependencies. All first-party artifacts
resolved inside that build. Lean checked the precise type of every export and
reported exactly `propext`, `Classical.choice` and `Quot.sound` for each.
The type and axiom reports matched baseline byte for byte. Verification logs
are in `verification/baseline/`, `verification/checkpoint/` and
`verification/milestones/`. The logs in `verification/rejected-trial/`
document a discarded experiment. Separate whole-environment kernel replay and
Comparator checks were reported upstream and were not repeated for this checkpoint.

## What changed

| Required proof source | Physical lines | Nonblank noncomment code lines | Bytes |
| --- | ---: | ---: | ---: |
| Upstream compact baseline | 112,827 | 76,149 | 7,420,187 |
| Short columns and explicit index | 112,822 | 76,151 | 7,419,535 |
| Delivered checkpoint | 112,819 | 76,149 | 7,419,292 |

The first change uses the known spanning set of short columns directly and
carries the index bound to the final comparison. The second bounds the height
loss on the missing rows, then cancels their common dimension factor. These
are local simplifications of the existing full Dirichlet GRH argument.
`GUIDE.md` maps the proof and `SIMPLIFICATION.md` records its dependencies.
