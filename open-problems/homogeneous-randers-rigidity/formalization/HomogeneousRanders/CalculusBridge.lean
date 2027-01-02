import HomogeneousRanders.Analytic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Global scalar calculus on the open radial interval

Actual source candidates using the mean-value theorem. The separate
endpoint regularity and volume-preserving flow arguments in the paper
are not bypassed by these one-dimensional lemmas.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

/-- Any differentiable real function of derivative zero on the open
interval (0,1) is constant there. -/
theorem zeroDerivativeConst01 (f : ℝ → ℝ)
    (h : ∀ x, 0<x → x<1 → HasDerivAt f 0 x)
    (a b : ℝ) (ha : 0<a) (ha1 : a<1) (hb : 0<b) (hb1 : b<1) :
    f a=f b := by
  have ordered : ∀ u v : ℝ, 0<u → u<1 → 0<v → v<1 → u<v →
      f u=f v := by
    intro u v hu hu1 hv hv1 huv
    have hcont : ContinuousOn f (Set.Icc u v) := by
      intro x hx
      exact (h x (lt_of_lt_of_le hu hx.1) (lt_of_le_of_lt hx.2 hv1)).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ f (Set.Ioo u v) := by
      intro x hx
      exact (h x (lt_trans hu hx.1) (lt_trans hx.2 hv1)).differentiableAt.differentiableWithinAt
    obtain ⟨w,hw,he⟩ := exists_deriv_eq_slope f huv hcont hdiff
    have hd0 := (h w (lt_trans hu hw.1) (lt_trans hw.2 hv1)).deriv
    rw [hd0] at he
    have hne : v-u ≠ 0 := ne_of_gt (sub_pos.mpr huv)
    have he' : f v-f u=0 := by
      calc
        f v-f u=0*(v-u) := (div_eq_iff hne).mp he.symm
        _=0 := zero_mul _
    linarith
  rcases lt_trichotomy a b with hab | hab | hab
  · exact ordered a b ha ha1 hb hb1 hab
  · exact congrArg f hab
  · exact (ordered b a hb hb1 ha ha1 hab).symm

/-- Genuine integration of c=1 in the open ball radius, preceding the
derivative-at-zero condition which makes C vanish. -/
theorem radialLinearInterior (ψ ψd : ℝ → ℝ)
    (hψ : ∀ r, 0<r → r<1 → HasDerivAt ψ (ψd r) r)
    (hODE : ∀ r, 0<r → r<1 → ψ r-r*ψd r=1) :
    ∃ C : ℝ, ∀ r, 0<r → r<1 → ψ r=1+C*r := by
  let f := fun x => (ψ x-1)/x
  have hdf : ∀ r, 0<r → r<1 → HasDerivAt f 0 r := by
    intro r hr hr1
    exact radialUnitQuotientDerivative ψ r (ψd r) (ne_of_gt hr)
      (hψ r hr hr1) (hODE r hr hr1)
  refine ⟨f (1/2),?_⟩
  intro r hr hr1
  have h := zeroDerivativeConst01 f hdf r (1/2) hr hr1 (by norm_num) (by norm_num)
  change (ψ r-1)/r=f (1/2) at h
  have he := (div_eq_iff (ne_of_gt hr)).mp h
  linarith

/-- Integration of the scalar coefficient obtained from the two
mixed-Hessian eigenvalues. -/
theorem radialQuadraticInterior (ψ : ℝ → ℝ) (τ : ℝ)
    (h : ∀ r, 0<r → r<1 →
      HasDerivAt (fun t => (ψ t)^2) (2*τ*r) r) :
    ∃ a : ℝ, ∀ r, 0<r → r<1 → (ψ r)^2=a+τ*r^2 := by
  let f := fun x => (ψ x)^2-τ*x^2
  have hdf : ∀ r, 0<r → r<1 → HasDerivAt f 0 r := by
    intro r hr hr1
    have hs := (hasDerivAt_id r).pow 2
    have hm := hs.const_mul τ
    have hd := (h r hr hr1).sub hm
    convert hd using 1
    simp only [id_eq]
    ring
  refine ⟨f (1/2),?_⟩
  intro r hr hr1
  have he := zeroDerivativeConst01 f hdf r (1/2) hr hr1 (by norm_num) (by norm_num)
  change (ψ r)^2-τ*r^2=f (1/2) at he
  linarith

/-- Exact elementary integral needed for the reciprocal-area estimate.
Proof requires the tangent substitution (or a continuous antiderivative
with a limit at π/2); it is explicitly an open analytic target. -/
def ReciprocalAreaIntegralGoal : Prop :=
  ∀ «λ» μ : ℝ, 0<«λ» → 0<μ →
    (∫ t in (0:ℝ)..Real.pi,
       1/(«λ»*(Real.cos t)^2+μ*(Real.sin t)^2)) =
       Real.pi/Real.sqrt («λ»*μ)

end
end HomogeneousRanders
