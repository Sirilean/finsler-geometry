# Build instructions

The adjacent .lean file is a browsable copy of the terminal module (original path: `src/NativeOriginalNonclosedGlobalAtlas.lean`). Run the commands below from the extracted [full source archive](../lean-source.zip), not from this preview directory.

# Landsberg → Berwald, dimension ≥ 4: full project Lean source

This archive contains the **entire project-module import closure** reconstructed for the verified final noncompact theorem: 3,571 project `.lean` files (377,726 physical lines), including reused project vendor sources and the final coordinate and atlas theorems. It is a source distribution, not a copy of Lean, Mathlib, or compiled caches. Physical lines include comments and blank lines.

The main declaration is
`Landsberg.CompactBerwald.native_original_nonclosed_global_landsberg_is_berwald`
in `src/NativeOriginalNonclosedGlobalAtlas.lean`. It proves `GlobalBerwaldOnAtlas` from `RegularGlobalFinslerEnergy`, `GlobalLandsbergOnAtlas` and `4 ≤ finrank ℝ V` on the actual Mathlib tangent bundle. This formulation does not assume a compact or complete base. It does not address dimension three.

## Validation and limits

- The final coordinate, atlas-domain and global atlas modules were separately replayed strictly on the established Linux dependency baseline. Their proof/axiom logs are included. The final proof has only `propext`, `Classical.choice`, and `Quot.sound`.
- The project graph was derived from the binary imports Lean actually loaded, not from the union of workspace branches. There is one selected source per project module; metadata in `source-manifest.tsv` distinguishes historical object/source pins, unique matching retained source, and resolved declaration-fingerprint variants. A recorded cloud SHA identifies provenance; a new compilation is not required to reproduce the same binary bytes.
- `build.py --dry-run` checks all source hashes, source presence and the complete closed, acyclic project dependency graph. A fresh build of **all 3,571 project modules from the archive on a clean machine has not been completed**. In particular this does not claim a full macOS replay. It does not bundle the original private object environment.

## Rebuild

Requirements: Python 3.11+, Git, standard Lean/elan tooling, Lean 4.24.0 (commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b) and Mathlib commit f897ebcf72cd16f89ab4577d0c826cd14afaafc7. Allow several GiB for Mathlib and project build objects and substantial compile time. The verified project's cloud-only project objects alone total about 1.92 GiB before Mathlib. An existing checkout at the pinned commit and its cache can be reused.

From the extracted package, choose absolute paths for the two variables:

```sh
PROJECT=/absolute/path/to/extracted/package
MATHLIB=/absolute/path/to/pinned/mathlib4
python3 "$PROJECT/build.py" --dry-run
```

If needed, obtain Mathlib from its upstream repository: `https://github.com/leanprover-community/mathlib4`. In that checkout:

```sh
cd "$MATHLIB"
git checkout f897ebcf72cd16f89ab4577d0c826cd14afaafc7
lean --version
lake exe cache get
lake env python3 "$PROJECT/build.py" --mathlib "$MATHLIB" --out "$PROJECT/build"
```

If the cached Mathlib build specifically omits `Mathlib.Topology.Baire.LocallyCompactRegular`, build it first with `lake build Mathlib.Topology.Baire.LocallyCompactRegular` in the pinned checkout. The executable uses one serial Lean compilation process at a time and stops at the first compiler error. On an interrupted attempt (same source archive and output tree), add `--resume`. For a changed Mathlib or project, use a fresh output directory.

`SHA256SUMS` covers the archive contents except the checksum list itself. Extra supporting archive notes are in `verification/`. The archive does not contain filesystem links or binaries.
