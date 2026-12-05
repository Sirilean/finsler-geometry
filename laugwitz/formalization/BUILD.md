# Laugwitz flat-Hessian rigidity (dimension at least four)

The [source archive](../lean-source.zip) contains the complete project sources,
including the original licenses and vendored Moreira formalization. The files
beside this note are for convenient browsing; build from the archive.

On Linux x86-64, extract the archive in an empty directory and run:

```sh
bash scripts/bootstrap-pinned.sh --replay
```

The script pins Lean 4.37.0-rc1 and Mathlib
`f9388e8dd988e8a6727407b07c27e72b76b44de1`. It uses the upstream
Mathlib cache and freshly compiles the terminal theorem's project dependency
graph (855 modules). It then runs `#print axioms` on the dimension-four,
dimension-at-least-five, combined, punctured-domain and packaged statements.
The audit permits only `propext`, `Classical.choice` and `Quot.sound`.
It is a replay of the terminal dependency graph, not a claim that all
901 Lean files in the archive were built.

The main declaration is
[`Finsler.Paper.hessianEuclidean_quadratic_punctured`](LaugwitzOriginalConclusion.lean).
It applies to a smooth positive 1-homogeneous function on the entire punctured
space, with positive-definite Hessian of `F²/2` and vanishing Levi–Civita
curvature, and yields `F²` as a positive-definite quadratic form in the original
linear structure. Neither reversibility nor analyticity is assumed. A separate
three-dimensional theorem is not part of this archive’s audited scope.
