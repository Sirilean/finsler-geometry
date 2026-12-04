# Build instructions

The adjacent .lean file is a browsable copy of the terminal module (original path: `Landsberg_Closed_Dimension_At_Least_Four_Lean/Lean/NativeClosedTheorem.lean`). Run the commands below from the extracted [full source archive](../lean-source.zip), not from this preview directory.

# Closed smooth Landsberg → Berwald, dimension at least four
Lean source and reproducibility manifest. The endpoint is in the module
named by TARGETS.txt. TERMINAL_AXIOMS.txt gives the checked kernel assumptions.
The shared source from the prior four-dimensional project is included only
where transitively imported, with exact hashes.

Required: Lean 4.24.0 (797c613eb9b6), Python 3, a Mathlib checkout at
f897ebcf72cd16f89ab4577d0c826cd14afaafc7, and that checkout's built Mathlib
cache. From the pinned Mathlib checkout, use its standard cache workflow
(e.g. `lake exe cache get`) or build the required Mathlib imports. Then
run from this extracted directory:

```sh
python3 replay.py --mathlib /path/to/mathlib4 --output /path/to/empty/output
```

Lean and Mathlib caches are not bundled. If a partial Mathlib cache is used,
restore the imported artifacts or supply their Mathlib-only cache directory
with `--mathlib-overlay`. The replay never imports cached project modules. The replay checks the dependency and
source manifest, rebuilds all package theorem modules in a fresh object
directory, and prints the kernel axioms of the terminal theorem.
