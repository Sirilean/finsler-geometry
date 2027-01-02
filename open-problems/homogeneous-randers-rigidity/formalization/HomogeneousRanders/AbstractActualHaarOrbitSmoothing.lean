import HomogeneousRanders.AbstractActualIsometryLocalJetFormula
import HomogeneousRanders.ActualSphereActionPushforwardAverage

/-! Kernel smoothing in a continuous compact group action.
Left Haar invariance transfers the acting parameter from the
point argument to a genuine smooth matrix kernel. Thus the
averaged orbit is smooth in every smooth matrix parameter
without assuming smoothness of the original action.
A second lemma gives the genuine local smooth inverse of the
spatial averaged chart when its derivative is close to identity. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff
universe u v
variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
variable {X : Type*} [TopologicalSpace X] [MulAction K X] [ContinuousSMul K X]
variable {E H R : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
  [NormedRing H] [NormedAlgebra ℝ H] [FiniteDimensional ℝ H] [CompleteSpace H]
  [NormedAddCommGroup R] [NormedSpace ℝ R]

def abstractActualHaarSpatialAverage (μ : Measure K)
    (φ : K→* Hˣ) (κ : H→ℝ) (a : X→E) (x : X) : E :=
  ∫ g : K,κ (φ g).val • a (g⁻¹ • x) ∂μ

-- Keep the original section hypotheses; the proof needs fewer than the frozen signature.
set_option linter.unusedSectionVars false in
theorem abstractActualHaarOrbitParameterSmooth
    (μ : Measure K) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
    [FiniteDimensional ℝ E]
    (φ : K→* Hˣ) (hφ : Continuous φ)
    (κ : H→ℝ) (hκ : ContDiff ℝ ∞ κ)
    (a : X→E) (ha : Continuous a) (x : X)
    (g : R→K) (r₀ : R) (hg : ContDiffAt ℝ ∞ (fun r=>(φ (g r)).val) r₀) :
    ContDiffAt ℝ ∞ (fun r=>abstractActualHaarSpatialAverage μ φ κ a (g r • x)) r₀ := by
  let θ := fun k : K=>((φ k).val,a (k⁻¹ • x))
  have hθ : Continuous θ := (Units.continuous_val.comp hφ).prodMk
    (ha.comp (continuous_inv.smul continuous_const))
  let T := fun p : H×(H×E)=>κ (p.1*p.2.1) • p.2.2
  have hT : ContDiff ℝ ∞ T :=
    (hκ.comp (contDiff_fst.mul (contDiff_fst.comp contDiff_snd))).smul (contDiff_snd.comp contDiff_snd)
  letI : MeasurableSpace (H×E) := borel _
  letI : BorelSpace (H×E) := ⟨rfl⟩
  have hAvg := actualSmoothPushforwardIntegral μ θ hθ T hT
  have he : ∀ r,abstractActualHaarSpatialAverage μ φ κ a (g r • x)=
      ∫ k : K,T ((φ (g r)).val,θ k) ∂μ := by
    intro r
    unfold abstractActualHaarSpatialAverage
    rw [←integral_mul_left_eq_self (fun k : K=>κ (φ k).val • a (k⁻¹ • (g r • x))) (g r)]
    apply integral_congr_ae
    exact Eventually.of_forall (fun k=>by
      change κ (φ (g r * k)).val • a ((g r * k)⁻¹ • (g r • x)) =
        κ ((φ (g r)).val * (φ k).val) • a (k⁻¹ • x)
      rw [mul_inv_rev,mul_smul,inv_smul_smul,map_mul,Units.val_mul])
  exact (hAvg.contDiffAt.comp r₀ hg).congr_of_eventuallyEq (Eventually.of_forall he)

theorem abstractActualAverageNearIdentityInverse
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    (ν : Measure H) (A : Set H) (hA : IsCompact A)
    (hMass : ν A=1) (f : E×H→E) (hf : ContDiff ℝ ∞ f) (x₀ : E)
    (hClose : ∀ a∈A,‖fderiv ℝ (fun x=>f (x,a)) x₀-ContinuousLinearMap.id ℝ E‖≤(1/2:ℝ)) :
    ∃ e : OpenPartialHomeomorph E E,
      x₀∈e.source ∧ (e:E→E)=(fun x=>∫ a in A,f (x,a) ∂ν) ∧
      ContDiffAt ℝ ∞ e.symm (e x₀) := by
  let F := fun x : E=>∫ a in A,f (x,a) ∂ν
  have hμ : ν A≠⊤ := by rw [hMass];norm_num
  have hF : ContDiff ℝ ∞ F := actualCompactParametricIntegral_smooth ν A hA hμ f hf
  let D := fun a : H=>fderiv ℝ (fun x : E=>f (x,a)) x₀
  have hDformula (a : H) :
      D a=(fderiv ℝ f (x₀,a)).comp (ContinuousLinearMap.inl ℝ E H) := by
    have hmap : HasFDerivAt (fun x : E=>(x,a)) (ContinuousLinearMap.inl ℝ E H) x₀ :=
      (hasFDerivAt_id x₀).prodMk (hasFDerivAt_const a x₀)
    exact ((hf.differentiable (by simp) (x₀,a)).hasFDerivAt.comp x₀ hmap).fderiv
  have hDer : HasFDerivAt F (∫ a in A,D a ∂ν) x₀ := by
    simp_rw [hDformula]
    exact actualCompactParametricDerivative ν A hA hμ f (hf.of_le (by simp)) x₀
  have hD : Continuous D := by
    have he : D=(fun a=>(fderiv ℝ f (x₀,a)).comp (ContinuousLinearMap.inl ℝ E H)) :=
      funext hDformula
    rw [he]
    exact ((hf.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  letI : IsProbabilityMeasure (ν.restrict A) := ⟨by simpa using hMass⟩
  have hInt : IntegrableOn D A ν := by
    obtain ⟨b,hb⟩ := hA.bddAbove_image hD.norm.continuousOn
    exact (integrable_const b).mono' hD.aestronglyMeasurable
      ((ae_restrict_mem hA.measurableSet).mono fun t ht => hb ⟨t,ht,rfl⟩)
  have hConst : IntegrableOn (fun _ : H=>ContinuousLinearMap.id ℝ E) A ν :=
    integrable_const _
  have hEq : (∫ _ in A,ContinuousLinearMap.id ℝ E ∂ν)=ContinuousLinearMap.id ℝ E := by
    rw [setIntegral_const]
    have hReal : ν.real A=1 := by simp [Measure.real,hMass]
    rw [hReal,one_smul]
  have hNorm : ‖fderiv ℝ F x₀-ContinuousLinearMap.id ℝ E‖≤(1/2:ℝ) := by
    rw [hDer.fderiv,←hEq,←integral_sub hInt hConst]
    have hBound : ∀ᵐ a ∂(ν.restrict A), ‖D a-ContinuousLinearMap.id ℝ E‖≤(1/2:ℝ) :=
      (ae_restrict_mem hA.measurableSet).mono (fun a ha=>hClose a ha)
    simpa using norm_integral_le_of_norm_le_const hBound
  let L := fderiv ℝ F x₀
  have hInj : Injective L := by
    intro x y he
    have hz : L (x-y)=0 := by rw [map_sub,he,sub_self]
    have h := (ContinuousLinearMap.le_opNorm (L-ContinuousLinearMap.id ℝ E) (x-y)).trans
      (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))
    change ‖L (x-y)-(x-y)‖≤(1/2:ℝ)*‖x-y‖ at h
    rw [hz,zero_sub,norm_neg] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))
  let B := (LinearEquiv.ofBijective L.toLinearMap ⟨hInj,(LinearMap.injective_iff_surjective (f:=L.toLinearMap)).mp hInj⟩).toContinuousLinearEquiv
  have hd : HasFDerivAt F (B : E →L[ℝ] E) x₀ := (hF.differentiable (by simp) x₀).hasFDerivAt
  let e := hF.contDiffAt.toOpenPartialHomeomorph F hd (by simp)
  exact ⟨e,hF.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp),
    hF.contDiffAt.toOpenPartialHomeomorph_coe hd (by simp),
    by rw [hF.contDiffAt.toOpenPartialHomeomorph_coe hd (by simp)];exact hF.contDiffAt.to_localInverse hd (by simp)⟩

end
end HomogeneousRanders
