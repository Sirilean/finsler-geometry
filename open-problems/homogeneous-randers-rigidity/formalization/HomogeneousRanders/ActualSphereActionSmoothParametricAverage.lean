import HomogeneousRanders.ActualSmoothCompactExtension
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! All-order differentiation of a genuine integral over a
compact finite-dimensional parameter set. The finite-order
induction uses the fixed compact set and the first-derivative
dominated integral theorem at every step. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ContDiff

universe u


theorem actualCompactParametricDerivative
    {E H V : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (μ : Measure H) (K : Set H) (hK : IsCompact K) (hμ : μ K ≠ ⊤)
    (f : E×H→V) (hf : ContDiff ℝ 1 f) (x : E) :
    HasFDerivAt (fun y => ∫ t in K, f (y,t) ∂μ)
      (∫ t in K, (fderiv ℝ f (x,t)).comp (ContinuousLinearMap.inl ℝ E H) ∂μ) x := by
  let J := fun p : E×H => (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E H)
  have hJ : Continuous J := (hf.continuous_fderiv le_rfl).clm_comp continuous_const
  obtain ⟨B,hB⟩ := (isCompact_singleton (x:=x) |>.prod hK).bddAbove_image hJ.norm.continuousOn
  obtain ⟨U,W,hU,_,hx,hw,hsub⟩ := generalized_tube_lemma (isCompact_singleton (x:=x)) hK
    (isOpen_lt hJ.norm (continuous_const (y:=B+1)))
    (fun p hp => lt_of_le_of_lt (hB ⟨p,hp,rfl⟩) (lt_add_one _))
  obtain ⟨ε,hε,hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hx (mem_singleton x)))
  letI : IsFiniteMeasure (μ.restrict K) := ⟨by simp [hμ.lt_top]⟩
  have hc : ∀ y,Continuous (fun t => f (y,t)) :=
    fun y => hf.continuous.comp (continuous_const.prodMk continuous_id)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=fun y t => f (y,t)) (F':=fun y t => J (y,t)) (bound:=fun _=>B+1) hε
  · exact Eventually.of_forall (fun y=>(hc y).aestronglyMeasurable)
  · obtain ⟨b,hb⟩ := hK.bddAbove_image (hc x).norm.continuousOn
    exact (integrable_const b).mono' (hc x).aestronglyMeasurable ((ae_restrict_mem hK.measurableSet).mono fun t ht => hb ⟨t,ht,rfl⟩)
  · exact (hJ.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hK.measurableSet] with t ht
    intro y hy
    exact le_of_lt (hsub (show (y,t)∈U ×ˢ W from ⟨hεU hy, hw ht⟩))
  · exact integrable_const _
  · apply Eventually.of_forall
    intro t y _
    have h : HasFDerivAt (fun z:E => (z,t)) (ContinuousLinearMap.inl ℝ E H) y := by
      exact (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
    exact (hf.differentiable le_rfl (y,t)).hasFDerivAt.comp y h

theorem actualCompactParametricIntegral_order {k:ℕ}:
    ∀ {E H V:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
      [MeasurableSpace H] [BorelSpace H]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (μ:Measure H) (K:Set H) (_hK:IsCompact K) (_hμ:μ K≠⊤)
      (f:E×H→V),ContDiff ℝ ((k:WithTop ℕ∞)+1) f→
      ContDiff ℝ k (fun x:E=>∫ t in K,f (x,t) ∂μ):=by
  induction k with
  | zero =>
    intro E H V _ _ _ _ _ _ _ _ _ _ μ K hK hμ f hf
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
      (actualCompactParametricDerivative μ K hK hμ f (by simpa using hf) x).continuousAt)
  | succ k ih =>
    intro E H V _ _ _ _ _ _ _ _ _ _ μ K hK hμ f hf
    let A := fun y => ∫ t in K, f (y,t) ∂μ
    have hd := actualCompactParametricDerivative μ K hK hμ f (hf.of_le (by simp))
    rw [Nat.cast_succ]
    apply contDiff_succ_iff_fderiv.mpr
    refine ⟨fun x => (hd x).differentiableAt,by simp,?_⟩
    let J := fun p : E×H => (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E H)
    have hJ : ContDiff ℝ ((k:WithTop ℕ∞)+1) J :=
      (hf.fderiv_right (by rw [Nat.cast_succ])).clm_comp contDiff_const
    have he : fderiv ℝ A = fun y => ∫ t in K,J (y,t) ∂μ := funext fun y => (hd y).fderiv
    change ContDiff ℝ k (fderiv ℝ A)
    rw [he]
    exact ih μ K hK hμ J hJ

theorem actualCompactParametricIntegral_finite {k:ℕ}:
    ∀ {E H V:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
      [MeasurableSpace H] [BorelSpace H]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (μ:Measure H) (K:Set H) (_hK:IsCompact K) (_hμ:μ K≠⊤)
      (f:E×H→V),ContDiff ℝ ∞ f→
      ContDiff ℝ k (fun x:E=>∫ t in K,f (x,t) ∂μ):=by
  intro E H V _ _ _ _ _ _ _ _ _ _ μ K hK hμ f hf
  apply actualCompactParametricIntegral_order μ K hK hμ f
  simpa only [Nat.cast_succ] using contDiff_infty.mp hf (k+1)

theorem actualCompactParametricIntegral_smooth
    {E H V:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (μ:Measure H) (K:Set H) (hK:IsCompact K) (hμ:μ K≠⊤)
    (f:E×H→V) (hf:ContDiff ℝ ∞ f):
    ContDiff ℝ ∞ (fun x:E=>∫ t in K,f (x,t) ∂μ):=
  contDiff_infty.mpr fun k=>actualCompactParametricIntegral_finite (k:=k) μ K hK hμ f hf

end
end HomogeneousRanders
