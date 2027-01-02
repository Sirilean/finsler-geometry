import HomogeneousRanders.ActualKillingTimeKernel

/-! Differentiate the smooth parameterized integrand after the
finite jet pushforward. The time curve itself need only be
continuous, and no derivative of it occurs. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ContDiff

theorem actualSmoothPushforwardIntegralDerivative
    {G : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {E H V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [SecondCountableTopology V] [SecondCountableTopology (E→L[ℝ]V)]
    (μ : Measure G) [IsFiniteMeasure μ] (θ : G→H) (hθ : Continuous θ)
    (f : E×H→V) (hf : ContDiff ℝ ∞ f) (x : E) :
    HasFDerivAt (fun q:E=>∫ g:G,f (q,θ g) ∂μ)
      (∫ g:G,fderiv ℝ (fun q:E=>f (q,θ g)) x ∂μ) x := by
  let K := Set.range θ
  let ν := Measure.map θ μ
  have hK : IsCompact K := isCompact_range hθ
  have hPre : θ ⁻¹' K=univ := by ext g;simp [K]
  have hν : ν.restrict K=ν := by
    unfold ν
    rw [Measure.restrict_map_of_aemeasurable hθ.measurable.aemeasurable
      hK.isClosed.measurableSet,hPre,Measure.restrict_univ]
  have hμK : ν K≠⊤ := by
    unfold ν
    rw [Measure.map_apply hθ.measurable hK.isClosed.measurableSet,hPre]
    exact measure_ne_top μ univ
  have he' : (fun t:H=>fderiv ℝ (fun q:E=>f (q,t)) x)=
      fun t=>(fderiv ℝ f (x,t)).comp (ContinuousLinearMap.inl ℝ E H) := by
    funext t
    exact ((hf.differentiable (by simp) (x,t)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))).fderiv
  have hD := actualCompactParametricDerivative ν K hK hμK f (hf.of_le (by simp)) x
  rw [←he'] at hD
  have he : (fun q:E=>∫ t in K,f (q,t) ∂ν)=(fun q:E=>∫ g:G,f (q,θ g) ∂μ) := by
    funext q
    rw [hν]
    exact integral_map hθ.measurable.aemeasurable
      ((hf.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  have hder : Continuous (fun t:H=>fderiv ℝ (fun q:E=>f (q,t)) x) := by
    rw [he']
    exact ((hf.continuous_fderiv (by simp)).comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  rw [he,hν,integral_map hθ.measurable.aemeasurable hder.aestronglyMeasurable] at hD
  exact hD

theorem actualFiniteJetAverageHasFDerivAt
    {E H V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
    (a b : ℝ) (θ : ℝ→H) (hθ : Continuous θ)
    (Ψ : E×H→V) (hΨ : ContDiff ℝ ∞ Ψ)
    (ρ : ℝ→ℝ) (hρ : ContDiff ℝ ∞ ρ) (x : E) :
    HasFDerivAt (fun q:E=>∫ r in Icc a b,ρ r • Ψ (q,θ r))
      (∫ r in Icc a b,ρ r • fderiv ℝ (fun q:E=>Ψ (q,θ r)) x) x := by
  let G := Icc a b
  letI : CompactSpace G := isCompact_iff_compactSpace.mp isCompact_Icc
  let μ := Measure.comap (Subtype.val : G→ℝ) volume
  letI : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [(MeasurableEmbedding.subtype_coe (measurableSet_Icc : MeasurableSet (Icc a b))).comap_apply volume univ]
    simp
    exact (isCompact_Icc (a:=a) (b:=b)).measure_lt_top⟩
  let Θ : G→ℝ×H := fun r=>(r.val,θ r.val)
  have hΘ : Continuous Θ := continuous_subtype_val.prodMk (hθ.comp continuous_subtype_val)
  let f : E×(ℝ×H)→V := fun p=>ρ p.2.1 • Ψ (p.1,p.2.2)
  have hf : ContDiff ℝ ∞ f := (hρ.comp (contDiff_fst.comp contDiff_snd)).smul
    (hΨ.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))
  have hD := actualSmoothPushforwardIntegralDerivative μ Θ hΘ f hf x
  have he : (fun q:E=>∫ r : G,f (q,Θ r) ∂μ)=
      (fun q:E=>∫ r in Icc a b,ρ r • Ψ (q,θ r)) := by
    funext q
    exact integral_subtype_comap (μ:=volume) (s:=Icc a b) measurableSet_Icc (fun r => ρ r • Ψ (q,θ r))
  have hD' : ∀ r : G,fderiv ℝ (fun q:E=>f (q,Θ r)) x=
      ρ r.val • fderiv ℝ (fun q:E=>Ψ (q,θ r.val)) x := by
    intro r
    have h := (hΨ.comp (contDiff_id.prodMk (contDiff_const (c:=θ r.val)))).differentiable (by simp) x
    exact (h.hasFDerivAt.const_smul (ρ r.val)).fderiv
  rw [he] at hD
  have hInt : (∫ r : G,fderiv ℝ (fun q:E=>f (q,Θ r)) x ∂μ)=
      ∫ r in Icc a b,ρ r • fderiv ℝ (fun q:E=>Ψ (q,θ r)) x := by
    rw [←integral_subtype_comap measurableSet_Icc]
    exact integral_congr_ae (Filter.Eventually.of_forall hD')
  rwa [hInt] at hD

end
end HomogeneousRanders
