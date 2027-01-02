import HomogeneousRanders.ActualTraceFlowRegistration
import HomogeneousRanders.ActualSU2AreaFlowAveraging
import HomogeneousRanders.ActualRoundSphereAtlas

/-! Trace test integrated against the actual invariant probability.
The pointwise index is continuous by compact domination, so its
vanishing in average implies its vanishing at every state under the
stated full-support hypothesis. No scalar-curvature premise is used. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped Interval BigOperators
open Filter Topology Set MeasureTheory

theorem traceSineSquareIntegral :
    (∫ t in (0:ℝ)..Real.pi, Real.sin t^2)=Real.pi/2 := by
  let H := fun t : ℝ=>t/2-Real.sin (2*t)/4
  have hD : ∀ t,HasDerivAt H (Real.sin t^2) t := by
    intro t
    have h := (((hasDerivAt_id t).div_const 2).sub
      (((Real.hasDerivAt_sin (2*t)).comp t ((hasDerivAt_id t).const_mul 2)).div_const 4))
    convert h using 1
    rw [Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _=>hD t) ((Real.continuous_sin.pow 2).intervalIntegrable 0 Real.pi)
  rw [hI]
  simp [H,Real.sin_two_mul]

theorem traceCosineSquareIntegral :
    (∫ t in (0:ℝ)..Real.pi, Real.cos t^2)=Real.pi/2 := by
  have he : (fun t : ℝ=>Real.cos t^2)=(fun t=>1-Real.sin t^2) := by
    funext t
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [he,intervalIntegral.integral_sub (intervalIntegrable_const)
    ((Real.continuous_sin.pow 2).intervalIntegrable 0 Real.pi),
    intervalIntegral.integral_const,traceSineSquareIntegral]
  simp; ring

theorem continuousInvariantTraceAverage
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [T2Space X] [CompactSpace X] [FirstCountableTopology X]
    (f : ℝ→X→X) (hf : Continuous (fun p : ℝ×X=>f p.1 p.2))
    (g : X→ℝ) (hg : Continuous g) (μ : Measure X) (hμ : μ univ=1)
    (hfull : ∀ U : Set X,IsOpen U→U.Nonempty→μ U≠0)
    (hp : ∀ t,MeasurePreserving (f t) μ μ) (d : ℝ)
    (hI : ∀ x,0≤∫ t in 0..Real.pi,d*Real.cos t^2-g (f t x)*Real.sin t^2) :
    (∫ x,g x ∂μ)≤d ∧
      ((∫ x,g x ∂μ)=d→∀ x,(∫ t in 0..Real.pi,
        d*Real.cos t^2-g (f t x)*Real.sin t^2)=0) := by
  letI : IsFiniteMeasure μ:=⟨by rw [hμ];exact ENNReal.one_lt_top⟩
  let ν := su2FlowTimeMeasure
  let J := fun p : ℝ×X=>d*Real.cos p.1^2-g (f p.1 p.2)*Real.sin p.1^2
  let I := fun x : X=>∫ t,J (t,x) ∂ν
  have hc : Continuous J :=
    (continuous_const.mul ((Real.continuous_cos.comp continuous_fst).pow 2)).sub
      ((hg.comp hf).mul ((Real.continuous_sin.comp continuous_fst).pow 2))
  obtain ⟨M,hM₀⟩ := isCompact_univ.bddAbove_image hg.norm.continuousOn
  have hM : ∀ x : X,‖g x‖≤M := fun x=>hM₀ ⟨x,mem_univ x,rfl⟩
  have hbound : ∀ p,‖J p‖≤|d|+|M| := by
    intro p
    have hm : ‖g (f p.1 p.2)‖≤|M| := by
      exact (hM _).trans (le_abs_self _)
    have hs : (Real.sin p.1)^2≤1 := by nlinarith [Real.sin_sq_add_cos_sq p.1,sq_nonneg (Real.cos p.1)]
    have hco : (Real.cos p.1)^2≤1 := by nlinarith [Real.sin_sq_add_cos_sq p.1,sq_nonneg (Real.sin p.1)]
    calc
      _ ≤ ‖d*Real.cos p.1^2‖+‖g (f p.1 p.2)*Real.sin p.1^2‖ := norm_sub_le _ _
      _ = |d| * Real.cos p.1^2+‖g (f p.1 p.2)‖*Real.sin p.1^2 := by
        rw [norm_mul,norm_mul,Real.norm_eq_abs d,Real.norm_eq_abs (Real.cos p.1^2),
          Real.norm_eq_abs (Real.sin p.1^2),abs_of_nonneg (sq_nonneg (Real.cos p.1)),abs_of_nonneg (sq_nonneg (Real.sin p.1))]
      _ ≤ |d|+|M| := by
        have ha : |d| * Real.cos p.1^2≤|d| := by
          simpa using mul_le_mul_of_nonneg_left hco (abs_nonneg d)
        have hb : ‖g (f p.1 p.2)‖*Real.sin p.1^2≤|M| :=
          (by simpa using mul_le_mul_of_nonneg_left hs (norm_nonneg (g (f p.1 p.2))) :
            ‖g (f p.1 p.2)‖*Real.sin p.1^2≤‖g (f p.1 p.2)‖).trans hm
        exact add_le_add ha hb
  have hJI : Integrable J (ν.prod μ) :=
    (integrable_const (|d|+|M|)).mono' hc.aestronglyMeasurable (ae_of_all _ hbound)
  have hgI : Integrable g μ :=
    (integrable_const |M|).mono' hg.aestronglyMeasurable
      (ae_of_all _ (fun x=>(hM x).trans (le_abs_self _)))
  have hInner : ∀ t,(∫ x,J (t,x) ∂μ)=d*Real.cos t^2-(∫ x,g x ∂μ)*Real.sin t^2 := by
    intro t
    have hh := (actualPreservingIntegrableComp μ μ _ (hp t) g hg.measurable).mpr hgI
    unfold J
    dsimp only
    rw [integral_sub (integrable_const (d*Real.cos t^2)) (hh.mul_const (Real.sin t^2)),integral_const,
      integral_mul_const,actualPreservingIntegralComp μ μ _ (hp t) g hg.measurable,measureReal_def,hμ]
    simp
  have hAvg : (∫ x,I x ∂μ)=Real.pi/2*(d-(∫ x,g x ∂μ)) := by
    unfold I
    rw [←integral_integral_swap hJI]
    simp_rw [hInner]
    change (∫ t, d*Real.cos t^2-(∫ x,g x ∂μ)*Real.sin t^2 ∂su2FlowTimeMeasure)=_
    rw [su2FlowTimeIntegral,intervalIntegral.integral_sub
      (((continuous_const (y := d)).mul (Real.continuous_cos.pow 2)).intervalIntegrable 0 Real.pi)
      (((continuous_const (y := (∫ x,g x ∂μ))).mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      traceCosineSquareIntegral,traceSineSquareIntegral]
    ring
  have hIcon : Continuous I := by
    apply continuous_of_dominated (bound:=fun _ : ℝ=>|d|+|M|)
    · intro x
      exact (hc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    · intro x
      exact ae_of_all _ (fun t=>hbound (t,x))
    · exact integrable_const _
    · exact ae_of_all _ (fun t=>hc.comp (continuous_const.prodMk continuous_id))
  have hIn : ∀ x,0≤I x := by
    intro x
    unfold I ν
    rw [su2FlowTimeIntegral]
    exact hI x
  have hInt : Integrable I μ := by
    obtain ⟨N,hN⟩ := isCompact_univ.bddAbove_image hIcon.norm.continuousOn
    exact (integrable_const N).mono' hIcon.aestronglyMeasurable
      (ae_of_all _ (fun x=>hN ⟨x,mem_univ x,rfl⟩))
  have hi : 0 ≤ ∫ x,I x ∂μ := integral_nonneg hIn
  rw [hAvg] at hi
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right hi (by positivity : 0 < Real.pi/2)),?_⟩
  intro he x
  have hzero : (∫ x,I x ∂μ)=0 := by rw [hAvg,he,sub_self,mul_zero]
  have hIx : I x=0 := by
    by_contra hne
    have hpos : 0<I x := lt_of_le_of_ne (hIn x) (Ne.symm hne)
    let U := {y : X | 0<I y}
    have hU : IsOpen U := isOpen_lt continuous_const hIcon
    have hUN : U.Nonempty := ⟨x,hpos⟩
    have hUs : U ⊆ Function.support I := fun y hy=>ne_of_gt hy
    have hme : μ (Function.support I)≠0 := by
      intro hz
      exact hfull U hU hUN (measure_mono_null hUs hz)
    have hpositive := (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ hIn) hInt).mpr
      (pos_iff_ne_zero.mpr hme)
    linarith
  unfold I ν at hIx
  rwa [su2FlowTimeIntegral] at hIx

end
end HomogeneousRanders
