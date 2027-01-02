import HomogeneousRanders.ActualRoundForwardDistance

/-! Moving wind rotation removes exactly the actual navigation
velocity ball. The cumulative traversal clock is the original
F speed, not a fixed coordinate parameter. Its rotated velocity
has round speed equal to the original F speed. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Set Filter Topology
variable {m : ℕ}

theorem actualNavigationRotationCommutesWind
    (A : Matrix (Fin m) (Fin m) ℝ) (b t : ℝ) (u : Vec (Fin m)) :
    actualNavigationRotation A b t (ambientAct A u)=ambientAct A (actualNavigationRotation A b t u) := by
  by_cases hb : b=0
  · simp [actualNavigationRotation,hb]
  · let W := navigationWindLinear A
    let J := b⁻¹ • W
    rw [actualNavigationRotation,if_neg hb,complexScalarRotationApply,complexScalarRotationApply]
    change Real.cos (b*t) • W u+Real.sin (b*t) • J (W u)=
      W (Real.cos (b*t) • u+Real.sin (b*t) • J u)
    rw [map_add,map_smul,map_smul]
    have he : J (W u)=W (J u) := by
      change b⁻¹ • W (W u)=W (b⁻¹ • W u)
      rw [map_smul]
    rw [he]

theorem actualNavigationRotationInverse
    (A : Matrix (Fin m) (Fin m) ℝ) (b t : ℝ)
    (hA : Skew A) (hb : ConstantLength A b) (u : Vec (Fin m)) :
    actualNavigationRotation A b (-t) (actualNavigationRotation A b t u)=u := by
  by_cases h : b=0
  · simp [actualNavigationRotation,h]
  · let J := b⁻¹ • navigationWindLinear A
    have hJ := navigationWindComplexStructure A b hA hb h
    simp only [actualNavigationRotation,if_neg h,complexScalarRotationApply,mul_neg,
      Real.cos_neg,Real.sin_neg]
    change Real.cos (b*t) • (Real.cos (b*t) • u+Real.sin (b*t) • J u)+
      (-Real.sin (b*t)) • J (Real.cos (b*t) • u+Real.sin (b*t) • J u)=u
    rw [map_add,map_smul,map_smul,hJ.2,smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul]
    have he : Real.cos (b*t)*Real.cos (b*t)+(-Real.sin (b*t))*(-Real.sin (b*t))=1 := by
      nlinarith [Real.cos_sq_add_sin_sq (b*t)]
    calc
      _=(Real.cos (b*t)*Real.cos (b*t)+(-Real.sin (b*t))*(-Real.sin (b*t))) • u := by module
      _=u := by rw [he,one_smul]

theorem actualNavigationRotationJointSmooth (A : Matrix (Fin m) (Fin m) ℝ) (b : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ×Vec (Fin m)=>actualNavigationRotation A b z.1 z.2) := by
  by_cases h : b=0
  · simpa [actualNavigationRotation,h] using (contDiff_snd : ContDiff ℝ ∞ (fun z : ℝ×Vec (Fin m)=>z.2))
  · let J := (b⁻¹ • navigationWindLinear A).toContinuousLinearMap
    have hJ : ContDiff ℝ ∞ (fun z : ℝ×Vec (Fin m)=>J z.2) := J.contDiff.comp contDiff_snd
    simp only [actualNavigationRotation,if_neg h,complexScalarRotationApply]
    exact ((by fun_prop : ContDiff ℝ ∞ (fun z : ℝ×Vec (Fin m)=>Real.cos (b*z.1))).smul contDiff_snd).add
      ((by fun_prop : ContDiff ℝ ∞ (fun z : ℝ×Vec (Fin m)=>Real.sin (b*z.1))).smul hJ)

theorem actualNavigationMovingRotationDerivative
    (A : Matrix (Fin m) (Fin m) ℝ) (b : ℝ)
    (hA : Skew A) (hb : ConstantLength A b) (τ : ℝ→ℝ) (γ : ℝ→Vec (Fin m))
    (t c : ℝ) (v : Vec (Fin m)) (hτ : HasDerivAt τ c t) (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s=>actualNavigationRotation A b (-(τ s)) (γ s))
      (actualNavigationRotation A b (-(τ t)) (v-c • ambientAct A (γ t))) t := by
  by_cases h : b=0
  · have hzero (u : Vec (Fin m)) : ambientAct A u=0 := by
      apply roundDotSelfZero
      rw [navigationWindLengthPairing A b hb,h];ring
    simpa [actualNavigationRotation,h,hzero] using hγ
  · let W := navigationWindLinear A
    let J := b⁻¹ • W
    let j := J.toContinuousLinearMap
    have hJ := navigationWindComplexStructure A b hA hb h
    have hAj (u : Vec (Fin m)) : ambientAct A u=b • J u := by
      change ambientAct A u=b • (b⁻¹ • ambientAct A u)
      rw [smul_smul,mul_inv_cancel₀ h,one_smul]
    have hγJ := j.hasFDerivAt.comp_hasDerivAt t hγ
    have htime := hτ.neg.const_mul b
    have hc := (Real.hasDerivAt_cos (b*(-τ t))).comp t htime
    have hs := (Real.hasDerivAt_sin (b*(-τ t))).comp t htime
    have hd := (hc.smul hγ).add (hs.smul hγJ)
    simp only [actualNavigationRotation,if_neg h,complexScalarRotationApply] at *
    convert hd using 1
    change _ = _
    rw [map_sub,map_smul,hAj (γ t),map_smul,hJ.2]
    simp only [Function.comp_apply,Pi.neg_apply,show (⇑j) = (⇑J) from rfl]
    module

theorem actualNavigationSpeedRoundShift
    (F : SphereMetric (Fin m)) (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : Skew A) (hNav : NavigationSupport F.F A)
    (x v : Vec (Fin m)) (hx : OnSphere x) (hv : Tangent x v) :
    roundLength (v-F.F x v • ambientAct A x)=F.F x v := by
  by_cases h : v=0
  · rw [h,F.zero x hx,zero_smul,sub_zero];simp [roundLength,dot]
  have hf := F.positive x v hx hv h
  have he := actualNavigationBoundaryEquation F x (ambientAct A x) hx
    (actualNavigationWindTangent A hA x) (fun p hp=>hNav x p hx hp) v hv h
  unfold roundLength
  rw [he,Real.sqrt_sq_eq_abs,abs_of_nonneg hf.le]

theorem actualNavigationMovingRotationSpeed
    (F : SphereMetric (Fin m)) (A : Matrix (Fin m) (Fin m) ℝ) (b : ℝ)
    (hA : Skew A) (hb : ConstantLength A b) (hNav : NavigationSupport F.F A)
    (τ : ℝ→ℝ) (γ : ℝ→Vec (Fin m)) (t : ℝ)
    (hτ : HasDerivAt τ (F.F (γ t) (deriv γ t)) t)
    (hγ : DifferentiableAt ℝ γ t) (hx : OnSphere (γ t)) (hv : Tangent (γ t) (deriv γ t)) :
    let δ := fun s=>actualNavigationRotation A b (-τ s) (γ s)
    OnSphere (δ t) ∧ roundLength (deriv δ t)=F.F (γ t) (deriv γ t) := by
  let δ := fun s=>actualNavigationRotation A b (-τ s) (γ s)
  have hd := actualNavigationMovingRotationDerivative A b hA hb τ γ t _ _ hτ hγ.hasDerivAt
  have hR := actualNavigationRotationDot A b hA hb (-τ t)
  refine ⟨?_,?_⟩
  · change dot (δ t) (δ t)=1
    exact (hR _ _).trans hx
  · change roundLength (deriv δ t)=_
    rw [hd.deriv]
    unfold roundLength
    rw [hR]
    exact actualNavigationSpeedRoundShift F A hA hNav (γ t) (deriv γ t) hx hv

end
end HomogeneousRanders
