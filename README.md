# Finsler geometry: manuscripts, Lean sources, and research notes

This is a versioned research archive. Preprints and manuscripts are listed separately from Lean artifacts; the presence of both is not a claim that the exact public manuscript was formalized.

| Topic | Materials and scope |
| --- | --- |
| Closed two-dimensional example | Original torus manuscript, its LaTeX sources, and the Lean sources. Terminal declaration: [`Compact2D.closedTorusCounterexample_pureScale`](compact-2d/formalization/NativeSeedPureClosedActual.lean). [Build instructions](compact-2d/formalization/BUILD.md). The Lean encoding uses periodic coordinates, not a separate quotient-manifold API. |
| Closed manifolds, dimension at least four | [arXiv:2611.35968v1](https://arxiv.org/abs/2611.35968v1) and an independently packaged Lean development. Terminal declaration: [`Landsberg.Uniform.closed_smooth_landsberg_is_berwald`](closed-high-dimensional/formalization/NativeClosedTheorem.lean). [Build instructions](closed-high-dimensional/formalization/BUILD.md). Consult the enclosed README for replay and dependencies. |
| Open manifolds, dimension at least four | [arXiv:2612.05320v1](https://arxiv.org/abs/2612.05320v1) and the full Lean project source closure. Terminal declaration: [`Landsberg.CompactBerwald.native_original_nonclosed_global_landsberg_is_berwald`](open-high-dimensional/formalization/NativeOriginalNonclosedGlobalAtlas.lean). [Build instructions](open-high-dimensional/formalization/BUILD.md). The archived source graph and terminal replay have different verification scopes; a clean replay of all project modules from the source distribution is not claimed. |
| Noncompact three-dimensional problem | [2026-12-04 checkpoint](noncompact-3d/2026-12-04-central-section-and-fold.md): proofs of a central-section obstruction and a conditional physical crossing estimate. The general three-dimensional problem is not resolved by this note. |

Only source/configuration files and build documentation are distributed in the Lean archives; dependencies and compiled caches are not bundled. SHA-256 checksums identify the exact distributed files. Author lists and manuscript dates are preserved in the PDFs. A dated checkpoint identifies a snapshot, not a priority claim.
