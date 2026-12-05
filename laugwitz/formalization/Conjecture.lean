/-
Copyright (c) 2026 Laugwitz formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Laugwitz formalization contributors
-/
import Laugwitz.Geometry.AffineConnection
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The formal statement targeted by the project

This file freezes a candidate mathematical interface, not a proof.  The input is
an arbitrary function on the vector space, with hypotheses only away from zero;
in particular, it does not use the `MinkowskiNorm` structure and hence does not
assume subadditivity.
-/

open scoped ContDiff
open Set

namespace Finsler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The quadratic energy of an arbitrary real-valued function. -/
noncomputable def energy (F : E → ℝ) : E → ℝ := fun x ↦ (F x) ^ 2 / 2

/-- The Hessian metric associated with an arbitrary real-valued function. -/
noncomputable def hessianMetric (F : E → ℝ) : AffineMetric E :=
  fun x ↦ hessian (energy F) x

/-- Smoothness of a function is inherited by its quadratic energy. -/
theorem contDiffAt_energy {F : E → ℝ} {n : ℕ∞ω} {x : E}
    (hF : ContDiffAt ℝ n F x) : ContDiffAt ℝ n (energy F) x := by
  change ContDiffAt ℝ n (fun y ↦ (F y) ^ 2 / (2 : ℝ)) x
  exact (hF.pow 2).div_const 2

/-- The Hessian metric of a locally `C²` function is symmetric. -/
theorem hessianMetric_symmetric {F : E → ℝ} {x : E}
    (hF : ContDiffAt ℝ 2 F x) (v w : E) :
    hessianMetric F x v w = hessianMetric F x w v := by
  exact hessian_symmetric (contDiffAt_energy hF) v w

/-- Candidate Lean statement of the Laugwitz flat-Hessian rigidity theorem.
The value `F 0` is only an extension choice; positive homogeneity forces it to
be zero.  The flatness hypothesis uses the explicit affine curvature defined in
`AffineConnection.lean`.  Independent review of this statement is still needed. -/
def LaugwitzConjecture : Prop :=
  ∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V],
    4 ≤ Module.finrank ℝ V →
    ∀ F : V → ℝ,
      (∀ x, x ≠ 0 → 0 < F x) →
      (∀ {c : ℝ}, 0 < c → ∀ x, F (c • x) = c * F x) →
      ContDiffOn ℝ ∞ F {0}ᶜ →
      (∀ (x : V), x ∈ ({0}ᶜ : Set V) → ∀ v, v ≠ 0 → 0 < hessianMetric F x v v) →
      HasFlatLeviCivitaConnectionOn {0}ᶜ (hessianMetric F) →
      ∃ q : LinearMap.BilinForm ℝ V,
        (∀ u v, q u v = q v u) ∧
        (∀ v, v ≠ 0 → 0 < q v v) ∧
        ∀ y, y ≠ 0 → F y ^ 2 = q y y

end Finsler
