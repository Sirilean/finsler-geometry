# Homogeneous Randers rigidity — Lean source

This source-only release assembles 848 fixed modules from independently recorded strict/fresh Lean 4.24.0 verification evidence, plus one separately verified support module which is not counted toward the 848. Selected source and object hashes, named theorem axioms, imports and goal inventory are in `VERIFICATION-SUMMARY.json`. No private receipts, paths, logs or compiled artifacts are published here.

## Exact mathematical scope
The compact connected effective transitive sphere-action classification cited in the manuscript (Biller Theorem 3.1.1 and the standard transitive sphere-action list) is **not proved in Lean here**. It is represented by the explicit proposition `ClassicalBillerLinearModelGoal`. The classification theorems accepting `hClass : ClassicalBillerLinearModelGoal` are conditional on that external theorem; they do not assert it as an axiom or discharge it. The actual navigation converse, independent trace criterion and concrete standard-action results have their separate audited theorem bodies. The legacy arbitrary-coordinate matrix-only `CWCentralizerGoal` is overstrong and is not asserted; the normalized and actual diffeomorphism versions are audited separately.

## Rebuild
Use Lean `leanprover/lean4:v4.24.0`, Mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, and dependencies at revisions in `PUBLIC-PINS.json`. From this directory with elan/Lake available, run `lake update`, check the resulting Mathlib and transitive package revisions against the pins, then `lake exe cache get` (optional official Mathlib cache) and `lake build HomogeneousRanders`. The source package is assembled without a new Lean build; this build recipe has not been run by the assembler. Historical compiler flags varied; observed native verification used strict warnings, two threads, 3072 MB, and maxHeartbeats 1000000. A fresh Lake transitive build is an additional check, not a substitute for the recorded independent receipts.


## Supplemental verified endpoint theorems

Three additional source modules are independently dual-verified, separate
from the original 848 fixed modules and one support-only module. The
original HomogeneousRanders.lean umbrella and all 849 original selected Lean
sources are byte-for-byte unchanged. HomogeneousRanders.OptionalSupplemental
is a separate import-only convenience module; it introduces no theorem
and has not been separately compiled by this source assembler.

- **actualRoundQuotientIsometryClassification:** genuine two-sided quotient
  local isometry for the finite free smooth round-sphere actions in its
  hypotheses is equivalent to orthogonal conjugacy of their actual deck
  matrix sets.
- **actualPositiveWindQuotientIsometryClassification:** within normalized
  strictly positive-wind navigation models, with the stated finite free
  smooth deck action and Clifford-Wolf deck matrix hypotheses, genuine
  two-sided quotient local isometry is equivalent to equality of wind speed
  and finite deck group order.
- **optionalActualHomogeneousConstantTwoSphereQuotientClassification:** for
  homogeneous smooth two-dimensional normalized constant flag curvature
  one atlases and the stated simply-connected surjective covering, the
  constructed round-sphere quotient has the actual base homeomorphism,
  smooth quotient homogeneity, and deck matrices in {I, -I}. This theorem
  explicitly assumes ClassicalBillerLinearModelGoal.

The Biller compact connected effective transitive sphere-action
classification remains the named external mathematical input described
above, not an unconditional Lean theorem. No external-classical
hypothesis is silently discharged. The existing fixed-target count remains
848; these three modules are supplemental. See
SUPPLEMENTAL-VERIFICATION-SUMMARY.json and SUPPLEMENTAL-PUBLIC-PINS.json
for source/object/receipt checksums, the named theorem axiom audits and
public dependency pins. These files are sanitized evidence summaries,
not private receipts or compiler logs.

To rebuild the supplement in the pinned Lake checkout, after the original
setup above use **lake build +HomogeneousRanders.OptionalSupplemental**.
The four additional public objects were independently rebuilt from source
at the original exact Mathlib commit and package revisions under the
recorded strict public options, not taken from a different Mathlib version.
The rebuild recipe and aggregate are not claimed to be a newly run full
Lake build by this source-only assembler.
