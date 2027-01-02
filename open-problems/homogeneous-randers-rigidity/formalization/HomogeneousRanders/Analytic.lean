import HomogeneousRanders.Algebra
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Exact one-variable calculations and the critical-endpoint wedge

These lemmas do not deduce a common endpoint from presumed scalar
curvature. The underlying geodesic and global covering theorem is a
separate target, recorded in Goals.lean.
-/
namespace HomogeneousRanders
set_option autoImplicit false

/-- Positive denominator in the phase reparametrization. -/
theorem phaseDenominatorPositive (f g fp gp : ℝ)
    (hW : f*gp-fp*g=1) : 0 < f^2+g^2 := by
  by_contra! h
  have hf0 : f*f=0 := by nlinarith [sq_nonneg f,sq_nonneg g]
  have hg0 : g*g=0 := by nlinarith [sq_nonneg f,sq_nonneg g]
  have hf : f=0 := (mul_eq_zero.mp hf0).elim id id
  have hg : g=0 := (mul_eq_zero.mp hg0).elim id id
  simp [hf,hg] at hW

/-- The derivative of the radial quotient obtained from c=ψ-rψ'=1. -/
theorem radialUnitQuotientDerivative (ψ : ℝ → ℝ) (r d : ℝ)
    (hr : r ≠ 0) (hψ : HasDerivAt ψ d r)
    (hODE : ψ r-r*d=1) :
    HasDerivAt (fun x => (ψ x-1)/x) 0 r := by
  have hnum : HasDerivAt (fun x => ψ x-1) d r := hψ.sub_const 1
  have hden : HasDerivAt (fun x : ℝ => x) 1 r := hasDerivAt_id r
  have h := hnum.div hden hr
  convert h using 1
  · field_simp [hr]
    linarith

/-- Derivative identity after cross multiplying the two Hessian eigenvalues. -/
theorem radialProfileQuotientDerivative (ψ ψd : ℝ → ℝ) (r dd : ℝ)
    (hr : r ≠ 0) (hψ : HasDerivAt ψ (ψd r) r)
    (hψd : HasDerivAt ψd dd r)
    (hODE : ψ r*dd+(ψd r)^2=(ψ r*ψd r)/r) :
    HasDerivAt (fun x => (ψ x*ψd x)/x) 0 r := by
  have hprod := hψ.mul hψd
  have hden : HasDerivAt (fun x : ℝ => x) 1 r := hasDerivAt_id r
  have h := hprod.div hden hr
  convert h using 1
  · field_simp [hr] at hODE ⊢
    simp only [Pi.mul_apply]
    nlinarith [hODE]

/-- Differentiation of ψ² is the scalar chain rule used in the paper. -/
theorem profileSquareDerivative (ψ : ℝ → ℝ) (r d : ℝ)
    (hψ : HasDerivAt ψ d r) :
    HasDerivAt (fun x => (ψ x)^2) (2*ψ r*d) r := by
  convert hψ.mul hψ using 1
  · funext x
    exact pow_two (ψ x)
  · ring

/-- The zero-initial-value Taylor polynomial satisfies the initial
Jacobi third-derivative identities at the algebraic jet level. -/
theorem jacobiThirdJet (μ κ : ℝ) :
    ∃ a b c d : ℝ,
      a=0 ∧ b=μ ∧ 2*c=0 ∧ 6*d= -κ*μ := by
  refine ⟨0,μ,0,-κ*μ/6,rfl,rfl,by ring,by ring⟩

/-- Exact coefficient of the mixed quadratic form, not an evaluation
of the curvature at sampled coordinates. -/
theorem mixedGramJet (μ k : ℝ) :
    2*μ*(-μ*k/6)= -(μ^2*k)/3 := by ring

/-- The sine Taylor jet produces the required fourth-order coefficient. -/
theorem sineSquareJet (c : ℝ) :
    2*c*(-c^3/6)= -c^4/3 := by ring

/-- At the endpoint, a separating linear functional eliminates one
component of the wedge relation. -/
theorem endpointWedgeEliminate
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (u v : W) (a b : ℝ) (ℓ : W →ₗ[ℝ] ℝ)
    (hu : ℓ u=0) (hv : ℓ v=1)
    (h : b • u-a • v=0) : a=0 := by
  have h' := congrArg ℓ h
  simp only [map_sub,map_smul,map_zero,smul_eq_mul,hu,hv,mul_zero,mul_one] at h'
  linarith

/-- A nonzero coefficient in the wedge can be canceled before
applying the separating functional. -/
theorem endpointWedgeEliminateScaled
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (u v : W) (a b s : ℝ) (ℓ : W →ₗ[ℝ] ℝ)
    (hs : s ≠ 0) (hu : ℓ u=0) (hv : ℓ v=1)
    (h : s • (b • u-a • v)=0) : a=0 := by
  have h' := congrArg ℓ h
  simp only [map_sub,map_smul,map_zero,smul_eq_mul,hu,hv,mul_zero,mul_one] at h'
  have hz : s*(0-a)=0 := h'
  have hz' := (mul_eq_zero.mp hz).resolve_left hs
  linarith

/-- Mean-value sandwich: the end values force equality throughout. -/
theorem equalitySqueeze (A B C : ℝ) (hAB : A≤B) (hBC : B≤C)
    (hCA : C=A) : B=A := by linarith

/-- Cancellation of the two scalar amplitudes in an area expression.
This is only the integrand-level identity; changing integration variables
and establishing area preservation are tracked separately. -/
theorem phaseAreaIntegrand (ρ a b θ' : ℝ) (hρ : ρ ≠ 0) (ha : a ≠ 0)
    (hθ : ρ^2*θ'=1) :
    θ'*(b/a) = b/(ρ^2*a) := by
  have hθeq : θ'=1/ρ^2 := by
    apply (eq_div_iff (pow_ne_zero 2 hρ)).2
    simpa only [mul_comm] using hθ
  rw [hθeq]
  field_simp [hρ,ha]

end HomogeneousRanders
