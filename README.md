# Finsler geometry: manuscripts and Lean sources

This is a versioned research archive. Preprints and manuscripts are listed separately from Lean artifacts; the presence of both is not a claim that the exact public manuscript was formalized. The dated working revisions are temporary manuscript archives based on the respective arXiv v1 preprints, not arXiv replacements or journal submissions.

| Topic | Materials and scope |
| --- | --- |
| Closed two-dimensional example | Original torus manuscript, its LaTeX sources, and the Lean sources. Terminal declaration: [`Compact2D.closedTorusCounterexample_pureScale`](compact-2d/formalization/NativeSeedPureClosedActual.lean). [Build instructions](compact-2d/formalization/BUILD.md). The Lean encoding uses periodic coordinates, not a separate quotient-manifold API. |
| Closed manifolds, dimension at least four | [Original arXiv v1 PDF](closed-high-dimensional/arxiv-2611.35968v1.pdf), [temporary working revision](closed-high-dimensional/working-revision-2026-12-04/), and an independently packaged Lean development. Terminal declaration: [`Landsberg.Uniform.closed_smooth_landsberg_is_berwald`](closed-high-dimensional/formalization/NativeClosedTheorem.lean). [Build instructions](closed-high-dimensional/formalization/BUILD.md). Consult the enclosed README for replay and dependencies. |
| Open manifolds, dimension at least four | [Original arXiv v1 PDF](open-high-dimensional/arxiv-2612.05320v1.pdf), [temporary working revision](open-high-dimensional/working-revision-2026-12-04/), and the full Lean project source closure. Terminal declaration: [`Landsberg.CompactBerwald.native_original_nonclosed_global_landsberg_is_berwald`](open-high-dimensional/formalization/NativeOriginalNonclosedGlobalAtlas.lean). [Build instructions](open-high-dimensional/formalization/BUILD.md). The archived source graph and terminal replay have different verification scopes; a clean replay of all project modules from the source distribution is not claimed. |
| Laugwitz flat-Hessian rigidity, dimension at least four | [Original arXiv v1 PDF](laugwitz/arxiv-2612.09426v1.pdf), [original arXiv LaTeX source](laugwitz/arxiv-2612.09426v1-source.tar.gz), and [Lean source archive](laugwitz/lean-source.zip). Terminal declaration: [`Finsler.Paper.hessianEuclidean_quadratic_punctured`](laugwitz/formalization/LaugwitzOriginalConclusion.lean). [Build and audit instructions](laugwitz/formalization/BUILD.md). |

Only source/configuration files and build documentation are distributed in the Lean archives; dependencies and compiled caches are not bundled. SHA-256 checksums identify the exact distributed files. Author lists and manuscript dates are preserved in the PDFs.

## Research-process monographs

Chinese research notes, with abstracts, tables of contents, derivations, documented successful and unsuccessful routes, source limitations, and references. These are research archives, not replacements for the manuscripts or new formal verification claims.

- [Closed two-dimensional Landsberg counterexample](compact-2d/research-notes.pdf) (35 pages)
- [Closed-manifold Landsberg–Berwald proof, dimension at least four](closed-high-dimensional/research-notes.pdf) (14 pages), [LaTeX source](closed-high-dimensional/research-notes.tex)
- [Open-manifold Landsberg–Berwald proof, dimension at least four](open-high-dimensional/research-notes.pdf) (31 pages)
- [Laugwitz flat-Hessian rigidity, dimension at least four](laugwitz/research-notes.pdf) (20 pages)
- [Open three-dimensional case: multi-volume research notes](open-3d/research-notes/) (Volumes I–XI, 3,251 pages; Volumes I–VII cover 647 independent research notes; Volumes VIII–X preserve the complete 791-page earlier research-report collection with 69 reports and new guides; Vol. XI adds 99 pages of supplementary reports and previously unpublished sections; further supplementary records being organized). The Lean verification is ongoing.
 
The Laugwitz manuscript and source reproduce the publicly available [arXiv:2612.09426v1](https://arxiv.org/abs/2612.09426v1) as posted, with authors and source contents unchanged. The arXiv submission uses the [arXiv non-exclusive distribution license](https://arxiv.org/licenses/nonexclusive-distrib/1.0/); this archive does not relicense the work.

## Further research articles

- [Non-Zoll Finsler two-spheres of constant flag curvature without Killing fields](open-problems/non-zoll-no-killing/paper.pdf) (13 pages).
- [Randers rigidity of homogeneous Finsler spheres](open-problems/homogeneous-randers-rigidity/paper.pdf) (15 pages).
- [Frankel's intersection problem in Finsler geometry](open-problems/frankel-intersection/paper.pdf) (16 pages).

[Article index](open-problems/README.md).
