import HomogeneousRanders.GlobalScalarJacobiPhase

/-! Construct both full scalar Jacobi fundamental solutions
from the actual bounded angle ODE and explicit amplitude.
This supplies global existence and exact initial data for
any continuous curvature coefficient on the original line. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped Interval

def scalarJacobiAmplitudeRate (κ θ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1-κ t)*Real.sin (θ t)*Real.cos (θ t)

def scalarJacobiAmplitude (κ θ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (∫ r in (0:ℝ)..t, scalarJacobiAmplitudeRate κ θ r)

theorem scalarJacobiAmplitudeDerivative (κ θ : ℝ → ℝ)
    (hκ : Continuous κ) (hθ : Continuous θ) (t : ℝ) :
    HasDerivAt (scalarJacobiAmplitude κ θ)
      (scalarJacobiAmplitude κ θ t*scalarJacobiAmplitudeRate κ θ t) t := by
  have hc : Continuous (scalarJacobiAmplitudeRate κ θ) := by
    unfold scalarJacobiAmplitudeRate
    exact ((continuous_const.sub hκ).mul (Real.continuous_sin.comp hθ)).mul (Real.continuous_cos.comp hθ)
  have hd := intervalIntegral.integral_hasDerivAt_right (a:=0) (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (nhds t)) hc.continuousAt
  exact hd.exp

theorem scalarJacobiAngleSolution (κ : ℝ → ℝ) (hκ : Continuous κ) (θ₀ : ℝ) :
    ∃ x v : ℝ → ℝ, x 0=Real.sin θ₀ ∧ v 0=Real.cos θ₀ ∧
      (∀ t, HasDerivAt x (v t) t) ∧
      (∀ t, HasDerivAt v (-κ t*x t) t) := by
  obtain ⟨θ,hθ0,hθ⟩ := scalarJacobiAngleGlobal κ hκ θ₀
  let R := scalarJacobiAmplitude κ θ
  let x := fun t => R t*Real.sin (θ t)
  let v := fun t => R t*Real.cos (θ t)
  have hθc : Continuous θ := continuous_iff_continuousAt.mpr (fun t => (hθ t).continuousAt)
  have hR0 : R 0=1 := by simp [R,scalarJacobiAmplitude]
  refine ⟨x,v,by simp [x,hR0,hθ0],by simp [v,hR0,hθ0],?_,?_⟩
  · intro t
    have hr := scalarJacobiAmplitudeDerivative κ θ hκ hθc t
    have h := hr.mul ((Real.hasDerivAt_sin (θ t)).comp t (hθ t))
    convert h using 1
    unfold scalarJacobiAmplitudeRate scalarJacobiAngleField
    dsimp only [v,R,Function.comp_apply]
    linear_combination -scalarJacobiAmplitude κ θ t * Real.cos (θ t) * Real.sin_sq_add_cos_sq (θ t)
  · intro t
    have hr := scalarJacobiAmplitudeDerivative κ θ hκ hθc t
    have h := hr.mul ((Real.hasDerivAt_cos (θ t)).comp t (hθ t))
    convert h using 1
    unfold scalarJacobiAmplitudeRate scalarJacobiAngleField
    dsimp only [x,R,Function.comp_apply]
    linear_combination scalarJacobiAmplitude κ θ t * κ t * Real.sin (θ t) * Real.sin_sq_add_cos_sq (θ t)

theorem actualGlobalScalarJacobiFundamentalPair (κ : ℝ → ℝ) (hκ : Continuous κ) :
    ∃ f fp g gp : ℝ → ℝ, f 0=1 ∧ fp 0=0 ∧ g 0=0 ∧ gp 0=1 ∧
      (∀ t, HasDerivAt f (fp t) t) ∧ (∀ t, HasDerivAt fp (-κ t*f t) t) ∧
      (∀ t, HasDerivAt g (gp t) t) ∧ (∀ t, HasDerivAt gp (-κ t*g t) t) ∧
      ∀ t, f t*gp t-fp t*g t=1 := by
  obtain ⟨f,fp,hf0,hfp0,hf,hfp⟩ := scalarJacobiAngleSolution κ hκ (Real.pi/2)
  obtain ⟨g,gp,hg0,hgp0,hg,hgp⟩ := scalarJacobiAngleSolution κ hκ 0
  simp at hf0 hfp0 hg0 hgp0
  refine ⟨f,fp,g,gp,hf0,hfp0,hg0,hgp0,hf,hfp,hg,hgp,?_⟩
  intro t
  have h := scalarJacobiWronskian κ f g fp gp hf hg hfp hgp t
  rw [hf0,hfp0,hg0,hgp0] at h
  linarith

end
end HomogeneousRanders
