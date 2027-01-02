import HomogeneousRanders.ActualFiniteJetAverageDerivative

/-! A near-identity average of smooth spatial representatives has a
genuine smooth local inverse. The radius is chosen from continuity
of the actual finite jet; the norm estimate uses a nonnegative
normalized kernel, not a hypothesis of invertibility. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set MeasureTheory
open scoped ContDiff

theorem actualAverageDerivativeNearIdentity
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    (θ : ℝ→H) (hθ : Continuous θ) (Ψ : E×H→E) (hΨ : ContDiff ℝ ∞ Ψ)
    (q₀ : E) (hId : fderiv ℝ (fun q=>Ψ (q,θ 0)) q₀=ContinuousLinearMap.id ℝ E) :
    ∃ ε>0,∃ ρ : ℝ→ℝ,ContDiff ℝ ∞ ρ ∧ (∀ r,0≤ρ r) ∧
      (∀ r,ε≤|r|→ρ r=0) ∧ (∫ r,ρ r)=1 ∧
      let H := fun q:E=>∫ r in Icc (-2*ε) (2*ε),ρ r • Ψ (q,θ r)
      ContDiff ℝ ∞ H ∧
      ∃ g : E→E,ContDiffAt ℝ ∞ g (H q₀) ∧
        g (H q₀)=q₀ ∧ ∀ᶠ q in nhds q₀,g (H q)=q := by
  let D := fun r=>fderiv ℝ (fun q=>Ψ (q,θ r)) q₀
  have hD : Continuous D := by
    have he : D=(fun r=>(fderiv ℝ Ψ (q₀,θ r)).comp (ContinuousLinearMap.inl ℝ E H)) := by
      funext r
      exact ((hΨ.differentiable (by simp) (q₀,θ r)).hasFDerivAt.comp q₀
        ((hasFDerivAt_id q₀).prodMk (hasFDerivAt_const (θ r) q₀))).fderiv
    rw [he]
    exact ((hΨ.continuous_fderiv (by simp)).comp (continuous_const.prodMk hθ)).clm_comp continuous_const
  have hD0 : D 0=ContinuousLinearMap.id ℝ E := hId
  obtain ⟨ε,hε,hnear⟩ := Metric.mem_nhds_iff.mp (hD.continuousAt.eventually
    (Metric.ball_mem_nhds (D 0) (by norm_num : 0<(1:ℝ)/2)))
  obtain ⟨ρ,hρ,hρpos,hρsupp,hρone⟩ := actualSmoothTimeKernel ε hε
  let I := Icc (-2*ε) (2*ε)
  let A := fun q:E=>∫ r in I,ρ r • Ψ (q,θ r)
  have hA : ContDiff ℝ ∞ A := by
    have h := actualFiniteJetTimeConvolutionSmooth (-2*ε) (2*ε) θ hθ Ψ hΨ ρ hρ
    simpa [A,I,Function.comp_def] using h.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun q:E=>((0:ℝ),q)))
  have hAD := actualFiniteJetAverageHasFDerivAt (-2*ε) (2*ε) θ hθ Ψ hΨ ρ hρ q₀
  have hρI : (∫ r in I,ρ r)=1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero _,hρone]
    intro r hr
    apply hρsupp
    unfold I at hr;rw [mem_Icc,not_and_or,not_le,not_le] at hr
    rcases hr with hr|hr
    · rw [abs_of_neg (by linarith)]
      linarith
    · rw [abs_of_pos (by linarith)]
      linarith
  let Id := ContinuousLinearMap.id ℝ E
  have hInt : IntegrableOn (fun r=>ρ r • D r) I volume :=
    (hρ.continuous.smul hD).continuousOn.integrableOn_compact isCompact_Icc
  have hIntId : IntegrableOn (fun r=>ρ r • Id) I volume :=
    (hρ.continuous.smul continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  have hdiff : ‖(∫ r in I,ρ r • D r)-Id‖≤(1:ℝ)/2 := by
    have hI : (∫ r in I,ρ r • Id)=Id := by rw [integral_smul_const,hρI,one_smul]
    rw [←hI,←integral_sub hInt hIntId]
    calc
      _≤∫ r in I,‖ρ r • D r-ρ r • Id‖ := norm_integral_le_integral_norm _
      _≤∫ r in I,ρ r*(1/2:ℝ) := by
        apply integral_mono_ae ((hInt.sub hIntId).norm)
          ((hρ.continuous.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc)
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with r hr
        change ‖ρ r • D r - ρ r • Id‖ ≤ ρ r * (1/2:ℝ)
        by_cases hrε : |r|<ε
        · have hd := hnear (show r∈Metric.ball 0 ε by simpa [Metric.mem_ball,Real.dist_eq] using hrε)
          change dist (D r) (D 0) < (1:ℝ)/2 at hd
          rw [dist_eq_norm,hD0] at hd
          rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hρpos r)]
          exact mul_le_mul_of_nonneg_left hd.le (hρpos r)
        · simp [hρsupp r (le_of_not_gt hrε)]
      _=1/2 := by rw [integral_mul_const,hρI,one_mul]
  let L := fderiv ℝ A q₀
  have hL : ‖L-Id‖≤(1:ℝ)/2 := by unfold L A I; rw [hAD.fderiv];exact hdiff
  have hLi : Function.Injective L := by
    apply (LinearMap.ker_eq_bot (f := L.toLinearMap)).mp
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    have hv0 : L v=0 := hv
    have hh := (L-Id).le_opNorm v
    have hn : ‖v‖≤(1:ℝ)/2*‖v‖ := by
      unfold Id at hh
      rw [ContinuousLinearMap.sub_apply,hv0,ContinuousLinearMap.id_apply,zero_sub,norm_neg] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
    exact norm_le_zero_iff.mp (by linarith)
  let L' := (LinearEquiv.ofBijective L.toLinearMap ⟨hLi,
    (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hLi⟩).toContinuousLinearEquiv
  have hLA : HasFDerivAt A (L' : E →L[ℝ] E) q₀ := (hA.differentiable (by simp) q₀).hasFDerivAt
  let g := hA.contDiffAt.localInverse hLA (by simp)
  refine ⟨ε,hε,ρ,hρ,hρpos,hρsupp,hρone,hA,g,
    hA.contDiffAt.to_localInverse hLA (by simp),
    hA.contDiffAt.localInverse_apply_image hLA (by simp),?_⟩
  let E₀ := hA.contDiffAt.toOpenPartialHomeomorph A hLA (by simp)
  filter_upwards [E₀.open_source.mem_nhds
    (hA.contDiffAt.mem_toOpenPartialHomeomorph_source hLA (by simp))] with q hq
  exact E₀.left_inv hq

end
end HomogeneousRanders
