# Build instructions

The adjacent .lean file is a browsable copy of the terminal module (original path: `Compact2D/NativeSeedPureClosedActual.lean`). Run the commands below from the extracted [full source archive](../lean-source.zip), not from this preview directory.

# A regular, non-Berwald Landsberg metric on the two-torus

Lean 4.19.0, with the Mathlib revision recorded in `lake-manifest.json`.

The final declaration is `Compact2D.closedTorusCounterexample_pureScale`.
It has type `Compact2D.ClosedTorusCounterexample`, with no theorem
arguments. `Acceptance.lean` checks the unconditioned type and prints
the proof's axioms.

The theorem is represented in the standard periodic covering coordinates
of the torus. It produces a positive, positively 2-homogeneous energy, zero
on zero vectors, smooth and strongly convex on the entire slit tangent
bundle, and invariant under both base-period translations. The canonical
spray and its genuine fibre derivatives define the Landsberg and Berwald
tensors. The former vanishes identically, the latter has a nonzero witness,
and nonreversibility has a witness. This package does not introduce a
separate Mathlib quotient-manifold or Finsler API.

The geometric descent is direct: local lifts of torus coordinates differ
by translations and have identity velocity transition. The energy and the
derivatives defining its Hessian, spray, and tensors therefore agree in
all lifted charts. The compact unit-direction bound and 2-homogeneity
give continuity of the descended norm at the zero section. This descent
explains the representation; it is not a separate formalization.

The proof includes construction of the actual oscillator family with
constant primitive period. The uniform positive diagonal for its period
kernel is obtained by the pure-scale route: the exact harmonic diagonal is
one at every trial profile, and the true branch adjoints have a uniform
second scale derivative. The all-order quantitative high gate uses the
same physical family. The geometric target is the one stated in the paper;
the proof organizes some analytic estimates differently.

## Reproduce

With the pinned toolchain, run from the extracted source folder:

```sh
lake build
lake env lean -j 1 Acceptance.lean
```

To skip recompilation of external dependencies, you can first restore
the Mathlib cache (`lake exe cache get`). That cache is not part of the
project's own builds. The source archive ships no proof binaries.
For a fresh project verification, keep the project's `.lake/build`
absent before starting. The expected axiom list contains exactly
`propext`, `Classical.choice`, and `Quot.sound`.
