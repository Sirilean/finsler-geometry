import HomogeneousRanders.ActualNavigationPathLower

/-! The principal round angle from x to the backwards wind orbit
of y changes at rate at most b. The smoothed angle removes
the two possible nondifferentiable polar instants. Thus the
root of angle(s)=s exists in [0,pi] and is unique for b<1. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Set Filter Topology MeasureTheory
variable {n : ℕ}

def actualNavigationAngle (A : CWMatrix n) (b : ℝ) (x y : Vec (Fin (n+1))) (t : ℝ) : ℝ :=
  Real.arccos (dot x (actualNavigationRotation A b (-t) y))

theorem actualNavigationAngleContinuous (A : CWMatrix n) (b : ℝ)
    (x y : Vec (Fin (n+1))) : Continuous (actualNavigationAngle A b x y) := by
  have hC := (actualNavigationRotationJointSmooth A b).continuous.comp
    (by fun_prop : Continuous (fun t : ℝ=>(-t,y)))
  have hd := (dotCLM x).continuous.comp hC
  simpa [actualNavigationAngle,Function.comp_def,dotCLM_apply,dotComm] using Real.continuous_arccos.comp hd

theorem actualNavigationOrbitRoundSpeed (A : CWMatrix n) (b : ℝ)
    (hA : Skew A) (hb : ConstantLength A b) (hb0 : 0≤b)
    (y : Vec (Fin (n+1))) (hy : OnSphere y) (t : ℝ) :
    let γ := fun r=>actualNavigationRotation A b (-r) y
    OnSphere (γ t) ∧ Tangent (γ t) (deriv γ t) ∧ roundLength (deriv γ t)=b := by
  let γ := fun r=>actualNavigationRotation A b (-r) y
  have hγS : OnSphere (γ t) := (actualNavigationRotationDot A b hA hb (-t) y y).trans hy
  have hD := (actualNavigationRotationDerivative A b hA hb y (-t)).scomp t (hasDerivAt_id t).neg
  have hd : HasDerivAt γ (-ambientAct A (γ t)) t := by simpa [γ, Function.comp_def] using hD
  refine ⟨hγS,?_,?_⟩
  · rw [hd.deriv]
    change dot (γ t) (-ambientAct A (γ t))=0
    rw [←neg_one_smul ℝ (ambientAct A (γ t)),dotSmulRight,
      show dot (γ t) (ambientAct A (γ t))=0 from actualNavigationWindTangent A hA (γ t),mul_zero]
  · rw [hd.deriv,actualRoundLengthNeg]
    unfold roundLength
    rw [navigationWindLengthPairing A b hb,show dot (γ t) (γ t)=1 from hγS,mul_one,
      Real.sqrt_sq_eq_abs,abs_of_nonneg hb0]

theorem actualNavigationAngleSlopeLe (A : CWMatrix n) (b : ℝ)
    (hA : Skew A) (hb : ConstantLength A b) (hb0 : 0≤b)
    (x y : Vec (Fin (n+1))) (hx : OnSphere x) (hy : OnSphere y)
    (s t : ℝ) (hst : s≤t) :
    actualNavigationAngle A b x y t-actualNavigationAngle A b x y s≤b*(t-s) := by
  let γ := fun r=>actualNavigationRotation A b (-r) y
  have hγC : Differentiable ℝ γ := by
    intro r
    exact ((actualNavigationRotationDerivative A b hA hb y (-r)).scomp r (hasDerivAt_id r).neg).differentiableAt
  have hs : ∀ r, OnSphere (γ r) ∧ Tangent (γ r) (deriv γ r) ∧ roundLength (deriv γ r)=b := actualNavigationOrbitRoundSpeed A b hA hb hb0 y hy
  change Real.arccos (dot x (γ t))-Real.arccos (dot x (γ s))≤b*(t-s)
  generalize γ = δ at hγC hs ⊢
  have hρ (ρ : ℝ) (hρ0 : 0≤ρ) (hρ1 : ρ<1) :
      Real.arccos (ρ*dot x (δ t))-Real.arccos (ρ*dot x (δ s))≤b*(t-s) := by
    let f := fun r=>Real.arccos (ρ*dot x (δ r))
    let g := fun r=> -(1/Real.sqrt (1-(ρ*dot x (δ r))^2))*(ρ*dot x (deriv δ r))
    have hd (r : ℝ) : HasDerivAt f (g r) r :=
      actualRoundRegularizedAngleDeriv x δ r (hγC r) hx
        (hs r).1 ρ hρ0 hρ1
    rcases hst.eq_or_lt with h|h
    · subst t; simp
    obtain ⟨r,_,he⟩ := exists_deriv_eq_slope f h
      (fun r _ => (hd r).continuousAt.continuousWithinAt)
      (fun r _ => (hd r).differentiableAt.differentiableWithinAt)
    change f t - f s ≤ b * (t-s)
    apply (div_le_iff₀ (sub_pos.mpr h)).mp
    rw [← he, (hd r).deriv]
    have h := hs r
    exact (actualRoundAngleDerivativeBound x (δ r) (deriv δ r) hx h.1 h.2.1 ρ hρ0 hρ1).trans_eq h.2.2
  let f := fun ρ : ℝ=>Real.arccos (ρ*dot x (δ t))-Real.arccos (ρ*dot x (δ s))
  have hf : Continuous f := by unfold f; fun_prop
  have hl : Tendsto f (nhdsWithin (1:ℝ) (Iio 1)) (nhds (f 1)) := hf.continuousAt.continuousWithinAt
  have he : ∀ᶠ ρ in nhdsWithin (1:ℝ) (Iio 1),f ρ≤b*(t-s) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (0:ℝ)<1 by norm_num))] with ρ hrho hρ'
    exact hρ ρ hρ'.le hrho
  have h := le_of_tendsto hl he
  simp only [f,one_mul] at h
  exact h

theorem actualNavigationRootStrict (A : CWMatrix n) (b : ℝ)
    (hA : Skew A) (hb : ConstantLength A b) (hb0 : 0≤b) (hb1 : b<1)
    (x y : Vec (Fin (n+1))) (hx : OnSphere x) (hy : OnSphere y) :
    StrictMono (fun t=>t-actualNavigationAngle A b x y t) := by
  intro s t hst
  have h := actualNavigationAngleSlopeLe A b hA hb hb0 x y hx hy s t hst.le
  have hp := mul_pos (sub_pos.mpr hb1) (sub_pos.mpr hst)
  linarith

theorem actualNavigationRootExists (A : CWMatrix n) (b : ℝ)
    (x y : Vec (Fin (n+1))) :
    ∃ t∈Icc (0:ℝ) Real.pi,actualNavigationAngle A b x y t=t := by
  let f := fun t=>t-actualNavigationAngle A b x y t
  have hf : Continuous f := continuous_id.sub (actualNavigationAngleContinuous A b x y)
  have h0 : f 0≤0 := by
    dsimp [f,actualNavigationAngle]
    linarith [Real.arccos_nonneg (dot x (actualNavigationRotation A b (-0) y))]
  have hpi : 0≤f Real.pi := by
    dsimp [f,actualNavigationAngle]
    linarith [Real.arccos_le_pi (dot x (actualNavigationRotation A b (-Real.pi) y))]
  have h := intermediate_value_Icc Real.pi_pos.le hf.continuousOn
  obtain ⟨t,ht,he⟩ := h (show (0:ℝ)∈Icc (f 0) (f Real.pi) from ⟨h0,hpi⟩)
  exact ⟨t,ht,by dsimp [f] at he;linarith⟩

end
end HomogeneousRanders
