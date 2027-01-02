import HomogeneousRanders.ActualSphereActionSmoothParametricAverage
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Weighted finite-dimensional compact parametric averaging.
The derivative is a genuine dominated integral, and a
nonnegative mass-one kernel supported where derivatives are
close to identity yields a smooth local inverse. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff
universe u
variable {E H : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

theorem weightedFiniteOrderInverse (m : WithTop ℕ∞) (hm : 1 ≤ m)
    (ν : Measure H) (A : Set H) (hA : IsCompact A) (hμ : ν A≠⊤)
    (f : E×H→E) (hf : ContDiff ℝ 1 f)
    (κ : H→ℝ) (hκ : ContDiff ℝ ∞ κ) (hpos : ∀ t,0≤κ t)
    (hAvg : ContDiff ℝ m (fun x:E => ∫ a in A,κ a • f (x,a) ∂ν))
    (hmass : (∫ t in A,κ t ∂ν)=1)
    (x₀ : E)
    (hClose : ∀ a∈A,κ a≠0→‖fderiv ℝ (fun x=>f (x,a)) x₀-ContinuousLinearMap.id ℝ E‖≤(1/2:ℝ)) :
    ∃ e : OpenPartialHomeomorph E E,
      x₀∈e.source ∧ (e:E→E)=(fun x=>∫ a in A,κ a • f (x,a) ∂ν) ∧
      ContDiffAt ℝ m e.symm (e x₀) := by
  let T := fun p : E×H=>κ p.2 • f p
  have hT : ContDiff ℝ 1 T := ((hκ.of_le (by simp)).comp contDiff_snd).smul hf
  let F := fun x : E=>∫ a in A,T (x,a) ∂ν
  have hF : ContDiff ℝ m F := hAvg
  let D := fun a : H=>fderiv ℝ (fun x : E=>f (x,a)) x₀
  have hDer := actualCompactParametricDerivative ν A hA hμ T hT x₀
  have hmap (a:H) : HasFDerivAt (fun x : E=>(x,a)) (ContinuousLinearMap.inl ℝ E H) x₀ :=
    (hasFDerivAt_id x₀).prodMk (hasFDerivAt_const a x₀)
  have hDerT : ∀ a,(fderiv ℝ T (x₀,a)).comp (ContinuousLinearMap.inl ℝ E H) = κ a • D a := by
    intro a
    have h := (hf.differentiable le_rfl (x₀,a)).hasFDerivAt.comp x₀ (hmap a)
    have ht := (hT.differentiable le_rfl (x₀,a)).hasFDerivAt.comp x₀ (hmap a)
    have hf' : HasFDerivAt (fun x:E=>f (x,a)) (D a) x₀ := h.differentiableAt.hasFDerivAt
    exact ht.unique (hf'.const_smul (κ a))
  letI : IsFiniteMeasure (ν.restrict A) := ⟨by simp [hμ.lt_top]⟩
  have hInt {V : Type u} [NormedAddCommGroup V] {g:H→V} (hg : Continuous g) :
      IntegrableOn g A ν := by
    obtain ⟨b,hb⟩ := hA.bddAbove_image hg.norm.continuousOn
    exact (integrable_const b).mono' hg.aestronglyMeasurable ((ae_restrict_mem hA.measurableSet).mono fun t ht => hb ⟨t,ht,rfl⟩)
  have hD : Continuous D := by
    have he : D=(fun a=>(fderiv ℝ f (x₀,a)).comp (ContinuousLinearMap.inl ℝ E H)) := by
      funext a
      exact ((hf.differentiable (by simp) (x₀,a)).hasFDerivAt.comp x₀
        (hmap a)).fderiv
    rw [he]
    exact ((hf.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  let Id := ContinuousLinearMap.id ℝ E
  have hI : IntegrableOn (fun r=>κ r • D r) A ν :=
    hInt (hκ.continuous.smul hD)
  have hIid : IntegrableOn (fun r=>κ r • Id) A ν :=
    hInt (hκ.continuous.smul continuous_const)
  have hNorm : ‖fderiv ℝ F x₀-Id‖≤(1/2:ℝ) := by
    unfold F;rw [hDer.fderiv]
    simp_rw [hDerT]
    have hEq : (∫ r in A,κ r • Id ∂ν)=Id := by rw [integral_smul_const,hmass,one_smul]
    rw [←hEq,←integral_sub hI hIid]
    calc
      _≤∫ r in A,‖κ r • D r-κ r • Id‖ ∂ν:=norm_integral_le_integral_norm _
      _≤∫ r in A,κ r*(1/2:ℝ) ∂ν:=by
        apply integral_mono_ae ((hI.sub hIid).norm)
          (show Integrable (fun r=>κ r*(1/2:ℝ)) (ν.restrict A) from by
            obtain ⟨b,hb⟩ := hA.bddAbove_image hκ.continuous.norm.continuousOn
            have hi : Integrable κ (ν.restrict A) := (integrable_const b).mono' hκ.continuous.aestronglyMeasurable ((ae_restrict_mem hA.measurableSet).mono fun t ht => hb ⟨t,ht,rfl⟩)
            exact hi.mul_const _)
        filter_upwards [ae_restrict_mem hA.isClosed.measurableSet] with r hr
        by_cases h : κ r=0
        · simp [h]
        · rw [Pi.sub_apply,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hpos r)]
          exact mul_le_mul_of_nonneg_left (hClose r hr h) (hpos r)
      _=1/2:=by rw [integral_mul_const,hmass,one_mul]
  let L := fderiv ℝ F x₀
  have hInj : Injective L := by
    intro x y he
    have hz : L (x-y)=0 := by rw [map_sub,he,sub_self]
    have h := (ContinuousLinearMap.le_opNorm (L-Id) (x-y)).trans
      (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))
    change ‖L (x-y)-(x-y)‖≤(1/2:ℝ)*‖x-y‖ at h
    rw [hz,zero_sub,norm_neg] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))
  let B := (LinearEquiv.ofBijective L.toLinearMap ⟨hInj,(LinearMap.injective_iff_surjective (f:=L.toLinearMap)).mp hInj⟩).toContinuousLinearEquiv
  have hd : HasFDerivAt F (B : E →L[ℝ] E) x₀ := (hF.differentiable hm x₀).hasFDerivAt
  let e := hF.contDiffAt.toOpenPartialHomeomorph F hd hm
  exact ⟨e,hF.contDiffAt.mem_toOpenPartialHomeomorph_source hd hm,
    hF.contDiffAt.toOpenPartialHomeomorph_coe hd hm,
    by rw [hF.contDiffAt.toOpenPartialHomeomorph_coe hd hm];exact hF.contDiffAt.to_localInverse hd hm⟩

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem compactFiniteOrderRepresentative {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
    [FiniteDimensional ℝ J] (k : ℕ) (f : J→E) (x : J) (hf : ContDiffAt ℝ ∞ f x) :
    ∃ g : J→E,ContDiff ℝ k g ∧ g =ᶠ[nhds x] f := by
  obtain ⟨U,hU,hfU⟩ := (contDiffAt_infty.mp hf k).contDiffOn le_rfl (by simp)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hU
  let b : ContDiffBump x := ⟨r/3,2*r/3,by positivity,by linarith⟩
  refine ⟨fun y=> b y • f y,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro y
    by_cases hy : y∈Metric.ball x r
    · exact b.contDiffAt.smul (hfU.contDiffAt (mem_of_superset (Metric.isOpen_ball.mem_nhds hy) hsub))
    · apply (contDiffAt_const (c:=(0:E))).congr_of_eventuallyEq
      have hd : b.rOut < dist y x := by
        change 2*r/3 < dist y x
        rw [Metric.mem_ball] at hy
        linarith
      filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually (lt_mem_nhds hd)] with z hz
      change b.rOut < dist z x at hz
      rw [b.zero_of_le_dist (le_of_lt hz),zero_smul]
  · filter_upwards [b.eventuallyEq_one] with y hy
    rw [show b y=1 from hy,one_smul]

theorem abstractActualWeightedParametricInverse
    (ν : Measure H) (A : Set H) (hA : IsCompact A) (hμ : ν A≠⊤)
    (f : E×H→E) (hf : ContDiff ℝ ∞ f)
    (κ : H→ℝ) (hκ : ContDiff ℝ ∞ κ) (hpos : ∀ t,0≤κ t)
    (hmass : (∫ t in A,κ t ∂ν)=1)
    (x₀ : E)
    (hClose : ∀ a∈A,κ a≠0→‖fderiv ℝ (fun x=>f (x,a)) x₀-ContinuousLinearMap.id ℝ E‖≤(1/2:ℝ)) :
    ∃ e : OpenPartialHomeomorph E E,
      x₀∈e.source ∧ (e:E→E)=(fun x=>∫ a in A,κ a • f (x,a) ∂ν) ∧
      ContDiffAt ℝ ∞ e.symm (e x₀) := by
  let T := fun p : E×H=>κ p.2 • f p
  have hT : ContDiff ℝ ∞ T := (hκ.comp contDiff_snd).smul hf
  let F := fun x : E=>∫ a in A,T (x,a) ∂ν
  have hF := actualCompactParametricIntegral_smooth ν A hA hμ T hT
  exact weightedFiniteOrderInverse ∞ (by simp) ν A hA hμ f (hf.of_le (by simp)) κ hκ hpos hF hmass x₀ hClose

end
end HomogeneousRanders
