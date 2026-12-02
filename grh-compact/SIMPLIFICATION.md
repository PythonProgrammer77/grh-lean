# Simplification of the compact edition

The current goal is meaningful, readable simplification of the full five-theorem
proof. The user removed the 10,000-line target at the clean recovery checkpoint.
Physical lines, nonblank noncomment code lines and bytes remain comparison measures.

## Baseline

The starting commit is `72fead102f663d5c7a407964a13dc0cf9d977207` in
`lsernau/grh-lean`. Work is local to `grh-compact/` on branch
`simplify-grh`. The sibling `grh/` is a separate Lake project.

| Item | Verified value |
| --- | --- |
| `lean-toolchain` | `leanprover/lean4:v4.35.0` |
| Executable | Lean 4.35.0, x86_64 Linux release, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| Lake | 5.0.0-src+eb6cafb |
| `lake-manifest.json` | format 1.3.0, SHA-256 `1390a02c1729c30db51ee0b19ea7199a129ed899ac571a48956da719573590ae` |
| Mathlib in lakefile, lockfile and checkout | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| `src/Statements.lean` | SHA-256 `79ef7ca776e42abe1f46caee13ea09bd19f1e2d0b1620d8d5d200258f33b47bf` |

All nine dependency checkout HEADs matched the lockfile and all nine had
clean Git status. The project initially had cached external artifacts and
no `.lake/build`. Its Lean search path contains the nine package artifact
directories, this compact project's build directory, and the pinned
toolchain. The clean first-party baseline build completed with 9,843 Lake
jobs. It emitted 290 warning lines. A subsequent Lean invocation checked
the exact type expression of each export and a second ran the axiom audit.
The upstream README also reports kernel replay and Comparator acceptance.
I did not run those two additional upstream checks.

| Audited theorem | Axioms reported by Lean |
| --- | --- |
| `riemannHypothesis` | `propext`, `Classical.choice`, `Quot.sound` |
| `riemannZeta_eq_zero_re` | `propext`, `Classical.choice`, `Quot.sound` |
| `LFunction_ne_zero_of_half_lt_re` | `propext`, `Classical.choice`, `Quot.sound` |
| `LFunction_eq_zero_re` | `propext`, `Classical.choice`, `Quot.sound` |
| `LFunction_eq_zero_re_of_isPrimitive` | `propext`, `Classical.choice`, `Quot.sound` |

### Source measurements

| Baseline scope | Files | Physical lines | Nonblank noncomment code lines | UTF-8 bytes |
| --- | ---: | ---: | ---: | ---: |
| Lib | 573 | 77,850 | 51,280 | 5,025,654 |
| New | 219 | 34,948 | 24,850 | 2,393,231 |
| Statements and Main | 2 | 29 | 19 | 1,302 |
| **Complete build input under src** | **794** | **112,827** | **76,149** | **7,420,187** |
| Upstream comparator fixture and axiom reporting script | 2 | 27 | 17 | 825 |
| All original Lean in the compact project | 796 | 112,854 | 76,166 | 7,421,012 |

`python3 scripts/count_source.py` measures every Lean file under `src`,
including all imports, auxiliary definitions and proofs. Physical lines
include comments and blank lines. Code lines have at least one
non-whitespace character outside line comments and nested block comments.
Inline code counts once, and quotes protect string contents. Bytes are
measured before decoding. Additional files or directories can be passed
explicitly. The comparator fixture contains five upstream `sorry`
placeholders. No file under `src` imports the fixture or an audit script.
There are no generated proof sources or external first-party proof data in
the initial build. Including the two new type and dependency diagnostics
brings the pre-edit inventory to 798 files, 112,911 physical lines,
76,213 code lines and 7,423,601 bytes. The initial 10,000-line goal used physical lines.

### What the five theorems say

1. `riemannHypothesis` has type Mathlib's `RiemannHypothesis`. For each
   complex s with ζ(s) = 0, excluding s = 1 and s = −2(n+1) for natural n,
   Re(s) = 1/2. There is no critical-strip hypothesis.
2. `riemannZeta_eq_zero_re` states the same formula under
   `RiemannZetaZerosOnLine`. The explicit cast of n to ℂ gives the same
   operation as the coercion in Mathlib.
3. `LFunction_ne_zero_of_half_lt_re` quantifies over every natural N with
   an instance of `NeZero N`, every complex Dirichlet character χ modulo N,
   and every complex s. Its premises are 1/2 < Re(s) and (χ ≠ 1 ∨ s ≠ 1).
   It asserts L(s,χ) ≠ 0. This includes nonprincipal characters at s = 1.
4. `LFunction_eq_zero_re` has the same moduli, characters and points. Given
   0 < Re(s), Re(s) < 1, and L(s,χ) = 0, it concludes Re(s) = 1/2.
5. `LFunction_eq_zero_re_of_isPrimitive` introduces χ.IsPrimitive before
   quantifying over s in the same open strip. The proof specializes (4).

I compared the source with the pinned Mathlib files under `Mathlib/`:

* `NumberTheory/LSeries/RiemannZeta.lean` defines ζ by
  `hurwitzZetaEven 0`, states its trivial zeros and defines the RH formula.
* `NumberTheory/DirichletCharacter/Basic.lean` defines the characters as
  `MulChar (ZMod N) ℂ`. Primitivity means the conductor equals N, where the
  conductor is the minimum level through which χ factors.
  `NumberTheory/MulChar/Basic.lean` gives the principal character value 1
  on units and 0 on nonunits. Lean's `Init/Data/NeZero.lean` supplies N ≠ 0.
* `NumberTheory/LSeries/DirichletContinuation.lean` defines
  `DirichletCharacter.LFunction` using `ZMod.LFunction`. In
  `NumberTheory/LSeries/ZMod.lean` this is a finite linear combination of
  Hurwitz zeta functions with the factor N^(−s). The continuation agrees
  with the Dirichlet series for Re(s) > 1 and specializes to ζ at modulus 1.
  `LFunction_ne_zero_of_one_le_re` in `LSeries/Nonvanishing.lean`
  supplies the closed half-plane Re(s) ≥ 1. The interval 1/2 < Re(s) < 1
  needs additional mathematics.

I found no mismatch between these five source statements and the claimed
scope in the README. The statement module imports only Mathlib.

## Dependency map and reduction candidates

A source traversal starting at `Main` visits **all 794** modules under
`src`. The only external import name at this boundary is `Mathlib`.
`Main` imports `New.Main`, whose direct imports are `Statements`,
`New.Data.DataExist` and `New.Endgame.LongForms`.

* The sole unconditional input to the five exports is `New.grh`.
  `New.zeta_zeros_on_line` specializes it at modulus 1 and applies the
  completed zeta functional equation. `New.zeros_on_line` uses the
  primitive functional equation, with the Euler factors from change of
  level accounted for by `LFunction_one_sub_eq_zero`.
* `New.grh` induces the character to modulus 18480 N, applies
  `entireL_ne_zero_of_primeError_le`, and supplies
  `eventually_primeError_le_rpow`. The criterion uses Landau's argument
  and simultaneous quadratic-twist nonvanishing.
* The eventual bound uses `exists_data`, a second-scale estimate
  `IsPolar.exists_window_sub_mul_le`, `Data.remainder_eq`, and
  `star_inequality`. The last compares upper and lower bounds for one
  family's covolume and divides by its positive ambient dimension.
* The upper bound `Data.exists_family_covolumeSq_le` chooses independent
  rows using A (`Data.short_forms`, integral column estimates and seesaw)
  and B (`Data.enough_forms`, a dimension estimate). The lower bound C
  (`Data.integral_forms_long`) applies the product formula to volume
  ratios for fit twists. It uses `Data.heightLe_volume_rows` (basis
  completion, crude rows and a determinant) and
  `Data.heightLe_volume_ratio_sq` (factorization into individual lifts
  and height estimates).

The largest areas by code lines are Lib/Shimura (5,972), Lib/Weil (5,924),
Lib/General (5,107), New/Filling (4,780), Lib/Cohomology (4,687),
Lib/ClassField (4,383), Lib/Adelic (4,336) and Lib/DiscreteSeries (3,982).
Removing import-unreachable modules gives zero reduction. Candidate work
is to trace first-party constants in the actual elaborated proofs, find
developments dispensable at the declaration level, and test whether the
large inputs to the dimension or covolume estimates can be replaced by
weaker, more direct bounds. Reformatting or deleting mathematical
explanations alone would leave 76,149 code lines.

### Evidence for choosing cuts

Deleting one vertex from the *import* graph and traversing from Main again
gives the following branch sizes. These counts include the omitted vertex.
They quantify what a replacement would have to make unnecessary.

| Omitted module | Modules lost | Code lines lost |
| --- | ---: | ---: |
| New.Endgame.LongForms | 582 | 58,929 |
| Lib.GaloisRep.Main.AvatarCompatibility | 117 | 12,381 |
| Lib.GaloisRep.Main.SeedRepresentation | 111 | 11,696 |
| New.Selmer.FitTwistsExist | 61 | 6,447 |
| New.Filling.FillingTheorem | 21 | 3,727 |

For example, the last module proves a quantitative spreading estimate for
ramified columns and also proves that the row dimension is positive.
Dropping the positivity conclusion from Theorem B would still require the
spreading estimate to select enough translates. Odd-rank compatibility
alone also falls short of the uses of spherical compatibility. The chosen
row rank is odd, the column rank is even, and the argument uses the
evenness of the number of lifts in the marked-prime analysis.

As a test of declaration-level tracing, I followed the two output proofs
of `New.Endgame.OneSidedCriterion` in Lean's elaborated environment.
They reach 259 first-party constants (including generated auxiliaries)
in nine modules. Their import closure has 18 modules. This is a local
measurement for those two lemmas. For example, they use the quadratic
twist estimate but use no declaration from `Lib.Analytic.Primes.AuxiliaryPrimes`
in its own right. Its prime-window estimate is used separately in
`New.Data.DataExist`.

A text scan found no exact repeated complete proof paragraphs longer
than 50 whitespace-separated words in the compact source. Repeated
*mathematical* operations include changing from an imprimitive character
to its conductor, transporting matrix identities across choices of
decidable equality, and scaling the same family of projected forms in
the two bounds. The compact source already calls Mathlib's
`IsCompact.eventually_forall_of_forall_eventually` and
`Complex.dist_le_div_mul_dist_of_mapsTo_ball` in the two candidate
wrappers identified by the scout. Neither replacement would eliminate a
long argument.

The main thread's recorded model is `gpt-6.2-astra` with `ultra`
reasoning. The single read-only scout was launched as `gpt-6-luna`
with `high` reasoning and reused for the bounded Mathlib search.
I also checked the four local propositions by definitional equality in
a separate Lean process importing only Statements, including replacing
primitivity by equality between the conductor and modulus. None of the
794 first-party module names has a conflicting compiled module in any
of the nine external package search directories.

The completed baseline traversal found **37,569 first-party constants in
all 794 modules**. This includes declarations generated by the elaborator.
The TSV containing their direct dependencies has SHA-256
`e4473c4767b54352c4712c55124d3437b910afe0dd4653462f8fd7c7e9588bff`.
The command below regenerates it from a built baseline. Among the
source ranges identified as theorem or lemma commands, only 79 (95 lines
including their attached documentation) lacked a matched constant in
this walk. Of these, 47 had no explicit source users in Lean's index.
All 47 are definitional simp lemmas proved by reflexivity. A proof term
can omit such a lemma even when the simplifier needs its rewrite rule
to find the proof. A source-only rebuild tests whether each cut works.

In the 791 modules with untouched source positions after the first two
proof changes, 10,282 distinct physical lines introduce a named
declaration reached by the baseline proofs. I intersected the term
traversal with Lean's source index and required a declaration keyword
and the matching last component of the name on the same source line.
This counts each physical line once. It includes 6,991 lemma lines and
2,125 definition lines. Keeping every one of those declarations as a
separate command already exceeded the original size target before
counting any multiline proof.

The declaration graph also distinguishes shared inputs. For example,
`sphericalCompat_of_odd` is needed on more than one route below
`star_inequality`. Bypassing just `integral_forms_long` does not eliminate
every use. A prospective shortcut to the lower bound would run the Gram
determinant on the span of the selected rows, avoiding completion by
`crude_rows`. The present factorization in
`Data.volume_iota_eq_prod_liftVolume` and the denominator bound control
the determinant on the **full** space of good forms. The selected span
has a dimension estimate but no proved invariance under the Hecke
operators. Restricting the determinant would require a new comparison.

There is also a precise limitation on using Theorem B to complete the
basis with more short translates. Let W have complex dimension d ≥ 1
and let H be a hyperplane. The single inclusion H → W satisfies the
actual `IsSpread` hypothesis with η = 1/(2d). Its images span only H.
Indeed, if a subspace F has dimension k and H ∩ F has dimension t,
then t ≤ k and t ≤ d − 1. After clearing denominators, the spread
bound follows from

    (d − 1)(d + k + 1) − 2dt = (d − 1)(k − t) + (d + 1)(d − 1 − t) ≥ 0.

I checked the inclusion example in Lean against the project's
`IsSpread` definition in the local diagnostic
`.lake/simplify/Hyperplane.lean`. Thus even an arbitrarily small
positive spread error, when compared across growing dimensions,
can leave a missing row. An argument specific to the actual translated
columns would be needed to replace the completion in Theorem C.

## Verified changes

### Use the short columns directly in the Gram bound

The short columns already span by `Data.span_short_ramifiedColumns`.
Theorem A now gives size and index bounds directly on this set for one
rational scaling of the projected Poincaré maps. This removes the
existentially specified family of maps, its defining equality and the
intermediate set inclusion. Theorem B supplies exactly the two dimension
estimates used for choosing translates. The chosen family now carries the
explicit upper bound for its index all the way to `star_inequality`.
The lower covolume estimate and the mathematical argument are the same.

| Required proof source | Files | Physical | Code | Bytes |
| --- | ---: | ---: | ---: | ---: |
| Baseline | 794 | 112,827 | 76,149 | 7,420,187 |
| Short-column and index change | 794 | 112,822 | 76,151 | 7,419,535 |

The shorter interface saves five physical lines and 652 bytes. The code
line count increases by two. I rebuilt the changed modules through
`Main`, checked all five exact types and compared both audit outputs
byte-for-byte to baseline. The logs are `.lake/simplify/short-index.log`,
`short-index-types.log` and `short-index-axioms.log`. The declaration
walk in the separate baseline process loaded its environment before
these edits.

### Bound only the missing dimensions

In `star_inequality`, write d for the row dimension, n for the number
selected, and h for the logarithmic length bound. The contribution of
the missing rows is (d − n)(−h). I bounded this one term using the
codimension estimate and the crude length estimate. The final scalar
comparison then follows by multiplying by the positive d and applying
linear arithmetic to the upper and lower covolume bounds. This removes
the second long comparison of total heights from the proof.

This stage has 112,819 physical lines, 76,149 code lines and 7,419,292
bytes in 794 build-input files. The incremental build through Main and
all five type and axiom checks passed. The logs have the prefix
`.lake/simplify/dimension-loss`.

### Compiling checkpoint and the failed rewrite-rule trial

| Proof revision | Physical | Code | Bytes | Change in code lines at this step |
| --- | ---: | ---: | ---: | ---: |
| `72fead1` baseline | 112,827 | 76,149 | 7,420,187 | — |
| `f8088c5` use short columns and carry the index explicitly | 112,822 | 76,151 | 7,419,535 | +2 |
| `412ffc7` bound the missing rows before cancellation | 112,819 | 76,149 | 7,419,292 | −2 |

I reran the full default Lake target at `412ffc7` in the project
checkout. It passed all 9,843 jobs. Both the exact-type output and the
five individual axiom reports matched baseline byte-for-byte. The logs
are in `.lake/simplify/recovery/`. Both the exported declaration source
and the statement-defining source match the original commit.

The trial removal of 47 reflexivity lemmas was confined to a separate
source copy in `/tmp`. Its first build started with no first-party compiled
artifacts. The third build attempt exposed five remaining failing targets:

* `FockTensor` needed pointwise evaluation of tensor products to rewrite
  its inner-product integral. `LogTheta` needed the constant-coefficient
  identity for its derivative and coefficient arguments.
* In `CyclicNorm`, the unreduced image of a base unit obstructed the
  product over cosets. In `SpaceBasic`, continuity of the matrix of a
  reindexed isometry needed its submatrix formula. In `ThetaStructure`,
  the induction on powers needed pullback along the identity.

I restored the two affected source files and the individual rules
`DiscreteUnits.val_ofBase`, `G.mat_reindex` and `LineBundle.pull_id`.
The shell invocation that restored the last rule ended with exit status
1. Its last command was `ps -C lake,lean`, which printed only its header.
The restore produced no traceback. I checked the three declarations in
the trial files, reran the restore steps under `set -e` in a separate
replica, and verified all three files kept identical SHA-256 hashes.

The fourth build reached a different proof, `fockMatrixCoeff_eq_realInner`.
After simplification its final call to `grind` had the negation of
`(0 : Model H) 0 = 0` in context. The removed rule
`Heisenberg.IsVacuum.zero_apply` is exactly the pointwise evaluation rule
for the zero vector. This is a source elaboration dependency that the
final proof term can omit. Trial sizes are excluded from the verified
counts above.

The complete fourth log named eight failing modules. The remaining
errors involved the Picard class of a product in `FlatClosure`,
`AppellHumbert` and `ArcExtension`, block matrices in
`SmoothFormPairing`, the integral Galois action in `WeilDataOfE`, and
coercions from `DiscreteUnits.ofNeZero` in `GaussSums`.
`KisinModuleDefs` exhausted the existing 4,000,000-heartbeat limit
during weak-head normalization and left further diagonal-tensor goals
open. The full log is `.lake/simplify/recovery/clean-build-4.log` with
SHA-256 `f61730b5bdecba71c16f2c12c9e29b0fd95e88bae1da58c8005e499e6f811828`.

I saved the failed patch locally, restored all 13 differing source
files directly from `412ffc7`, and compared all 794 restored sources
byte-for-byte with the committed project. I then re-elaborated all
eight previously failing files in separate Lean invocations, supplying
the committed checkpoint's imports and Lake setup options. All eight
passed at the original heartbeat limit. Their individual logs are
under `.lake/simplify/recovery/rechecks/`. The failed copy counted
112,778 physical lines, 76,126 code lines and 7,417,661 bytes. Its
23-line code reduction was rejected. No trial removal entered the
branch.

The independent clean build of the recovered proof at `412ffc7` completed
all 9,843 jobs. Its compact-only archive contained all 794 sources and
started with an empty first-party build directory. All 793 imported
first-party modules resolved inside that directory, as did Main. None
of the nine package build directories contained a first-party module of
the same name. The five type checks and the five axiom reports matched
the baseline byte for byte. I compared the clean sources against the
working checkpoint and retained the build, search path, type, axiom
and module-resolution logs under `.lake/simplify/recovery/`. The clean
build log has SHA-256
`9f923165f5b2fb5c79a7929c36cdfc1f2044a2972d8baf8c82b42100f2e9647a`.

## Recovery

Run from the compact edition's directory. The local logs in
`.lake/simplify/` survive ordinary incremental builds.

```sh
git status --short --branch
git log -5 --oneline
sha256sum lean-toolchain lake-manifest.json src/Statements.lean
lean --version
git -C .lake/packages/mathlib rev-parse HEAD
python3 scripts/count_source.py
free -h
ps -C lean,lake -o pid,ppid,etime,rss,comm
mkdir -p .lake/simplify
# If external artifacts are missing, fetch the pinned cache with lake exe cache get.
# In an interrupted build, resume this same invocation.
LEAN_NUM_THREADS=3 nice -n 10 lake --fail-fast build > .lake/simplify/build.log 2>&1
lake env lean scripts/CheckTypes.lean
lake env lean scripts/PrintAxioms.lean
# Writes the direct first-party dependencies to .lake/simplify/term-map.tsv.
lake env lean scripts/ProofDependencies.lean
```

Use the original commit for the original sources and attribution. The
active baseline log is `.lake/simplify/baseline-build.log`. Before
starting another build, inspect this log and running processes.

To reproduce the committed checkpoint independently from a fresh
directory, run the following from `grh-compact/` in Bash. Archiving the
compact subtree excludes the sibling implementation. The only shared
directory is the external package cache. The first-party output is
built inside the new directory.

```sh
set -euo pipefail
project_dir=$(pwd)
verify_dir=$(mktemp -d /var/tmp/grh-compact-checkpoint.XXXXXX)
git -C .. archive 412ffc7:grh-compact | tar -x -C "$verify_dir"
mkdir -p "$verify_dir/.lake/simplify"
ln -s "$project_dir/.lake/packages" "$verify_dir/.lake/packages"
cd "$verify_dir"
test ! -e .lake/build
unset LEAN_PATH LEAN_SRC_PATH
lake env printenv LEAN_PATH
free -h
ps -C lake,lean -o pid,ppid,etime,rss,comm || true
LEAN_NUM_THREADS=2 nice -n 12 lake --fail-fast build > .lake/simplify/build.log 2>&1
lake env lean scripts/CheckTypes.lean > .lake/simplify/CheckTypes.log
lake env lean scripts/PrintAxioms.lean > .lake/simplify/PrintAxioms.log
cmp "$project_dir/.lake/simplify/baseline-types.log" .lake/simplify/CheckTypes.log
cmp "$project_dir/.lake/simplify/baseline-axioms.log" .lake/simplify/PrintAxioms.log
python3 scripts/count_source.py
```
