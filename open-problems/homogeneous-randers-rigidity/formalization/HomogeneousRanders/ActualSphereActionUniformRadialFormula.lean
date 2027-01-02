import HomogeneousRanders.ActualSphereActionHaarAverage
import HomogeneousRanders.ActualSphereActionLocalSmoothExtension

/-! One common nonzero radial chart realizes every actual
isometry locally as a smooth function of the finite coordinate
jet at its fixed chart center. Thus smooth global parameter
representatives can be integrated after pushing Haar measure
to a compact finite-dimensional parameter set. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff

theorem actualSphereJet_uniformLocalFormula {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F)
    (p:Vec (Fin (n+1))) (hp:p≠0):
    ∃ x:RoundSphereType n,∃ Ψ:Vec (Fin (n+1))×
          (Vec (Fin (n+1))×(Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1))))→Vec (Fin (n+1)),
      ContDiff ℝ ∞ Ψ ∧
      ∀ᶠ z in nhds p,∀ (J:SphereJetField n) (hJ:J∈actualIsometryJetClosure F),
        sphereJetNormalizationFunction J hJ z=Ψ (z,(sphereJetValue J x,sphereJetLinear J x)):=by
  let y:=sphereNormalizePoint p hp
  obtain ⟨x,v,hv,hy,hNC⟩:=actualSphereActionNonzeroRadialCenter hn P hShort y
  have hloc:=actualSphereActionProjectedRadialInverseNear P x v hv hNC
  rw [hy] at hloc
  obtain ⟨g,hg,hg0,hginv⟩ := hloc
  let Q:=actualBoundaryProjection y.val y.property
  let Y:=fun z:Vec (Fin (n+1))=>(roundLength z)⁻¹ • z
  have hY:ContDiffAt ℝ ∞ Y p:=by
    have hL:ContDiffAt ℝ ∞ roundLength p:=by
      unfold roundLength
      exact (show ContDiff ℝ ∞ (fun z:Vec (Fin (n+1))=>dot z z) by unfold dot;fun_prop).contDiffAt.sqrt
        (roundDotSelfPositive _ hp).ne'
    exact (hL.inv (roundLengthPositive _ hp).ne').smul contDiffAt_id
  have hQ0:Q (Y p)=0:=actualBoundaryProjectionBaseZero y.val y.property
  let W:=fun z=>g (Q (Y z))
  have hW0:W p=v:=by simp [W,hQ0,hg0]
  have hWt : Tendsto (fun z => Q (Y z)) (𝓝 p) (𝓝 0) := by
    have h : Tendsto (fun z => Q (Y z)) (𝓝 p) (𝓝 (Q (Y p))) :=
      Q.continuous.continuousAt.comp hY.continuousAt
    rwa [hQ0] at h
  have hWnear : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ W z := by
    filter_upwards [hWt.eventually hg, isOpen_compl_singleton.mem_nhds hp] with z hgz hz
    have hL : ContDiffAt ℝ ∞ roundLength z := by
      unfold roundLength
      exact (show ContDiff ℝ ∞ (fun z:Vec (Fin (n+1))=>dot z z) by unfold dot;fun_prop).contDiffAt.sqrt
        (roundDotSelfPositive _ hz).ne'
    have hYz : ContDiffAt ℝ ∞ Y z := (hL.inv (roundLengthPositive _ hz).ne').smul contDiffAt_id
    exact hgz.comp z (Q.contDiff.contDiffAt.comp z hYz)
  let R:=fun z=>F.F x.val (W z).val
  have hR0:R p=F.F x.val v.val:=congrArg (fun w:collapseTangentSubmodule x.val=>F.F x.val w.val) hW0
  have hRp:0<R p:=by rw [hR0];exact F.positive _ _ x.property v.property hv
  let I:collapseTangentSubmodule x.val→L[ℝ]Vec (Fin (n+1)):=(collapseTangentSubmodule x.val).subtype.toContinuousLinearMap
  let U:=fun z=>(R z)⁻¹ • (W z).val
  have hV : ∀ᶠ z in 𝓝 p, (W z).val ≠ 0 := by
    have h : (W p).val ≠ 0 := by rwa [hW0]
    exact (I.continuous.continuousAt.comp hWnear.self_of_nhds.continuousAt).eventually_ne h
  have hRall : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ R z := by
    filter_upwards [hV,hWnear] with z hz hw
    exact (actualNormFibreSmooth F x.val (W z).val x.property (W z).property hz).comp z
      (I.contDiff.contDiffAt.comp z hw)
  have hR := hRall.self_of_nhds
  have hUall : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ U z := by
    filter_upwards [hV,hWnear,hRall] with z hz hw hr
    have hpos : 0 < R z := F.positive _ _ x.property (W z).property hz
    exact (hr.inv hpos.ne').smul (I.contDiff.contDiffAt.comp z hw)
  obtain ⟨R0,U0,hR0s,hU0,hRU⟩:=actualOpenSmoothRepresentativePair R U p hRall hUall
  let Ψ:=fun (b:Vec (Fin (n+1))×(Vec (Fin (n+1))×(Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1)))))=>
    (P.flow (b.2.1,b.2.2 (U0 b.1)) (R0 b.1)).1
  have hΨ:ContDiff ℝ ∞ Ψ:=by
    let H:=actualSphereActionJointSmoothFlow P.A P.smoothA P.compactA P.flow P.initial P.solution
    exact contDiff_fst.comp (H.comp ((hR0s.comp contDiff_fst).prodMk
      ((contDiff_fst.comp contDiff_snd).prodMk ((contDiff_snd.comp contDiff_snd).clm_apply (hU0.comp contDiff_fst)))))
  refine ⟨x,Ψ,hΨ,?_⟩
  have hN:∀ᶠ z in nhds p,z≠0:=isOpen_compl_singleton.mem_nhds hp
  let N:Vec (Fin (n+1))→RoundSphereType n:=fun z=>if hz:z=0 then y else sphereNormalizePoint z hz
  have hNY:(fun z=>(N z).val)=ᶠ[nhds p]Y:=by
    filter_upwards [hN] with z hz
    simp [N,hz,Y,sphereNormalizePoint]
  have hNc:ContinuousAt N p:=by
    apply tendsto_subtype_rng.mpr
    exact hY.continuousAt.congr_of_eventuallyEq hNY
  have hNp:N p=y:=by simp [N,hp,y]
  have hZ:∀ᶠ z in nhds p,actualRadialExp P x.val x.property (g (Q (N z).val))=N z:=
    by have ht := hNc.tendsto; rw [hNp] at ht; exact ht.eventually hginv
  have hRnear:∀ᶠ z in nhds p,0<R z:=hR.continuousAt.eventually (lt_mem_nhds hRp)
  filter_upwards [hRU,hN,hZ,hNY,hRnear] with z hz hzn hzi hzy hzr
  intro J hJ
  have he:actualRadialExp P x.val x.property (W z)=sphereNormalizePoint z hzn:=by
    unfold W
    rw [←hzy]
    simpa [N,hzn] using hzi
  have H:=sphereJetRadialEquivariance P J hJ x (W z)
  rw [he] at H
  let L:=sphereJetTangentMap J hJ x
  have hGauge:F.F (sphereJetPoint J hJ x).val (L (W z)).val=R z:=
    (actualIsometryJetClosure_preservesGauge J hJ x (W z).val (W z).property).2
  have HH:=congrArg Subtype.val H
  unfold actualRadialExp at HH
  rw [actualBoundaryRadialFlowEndpointPositive F _ _ 1 P.flow P.unitInvariant (L (W z)) (by rwa [hGauge]),one_mul] at HH
  change _ = (P.flow ((sphereJetPoint J hJ x).val, (F.F (sphereJetPoint J hJ x).val (L (W z)).val)⁻¹ • (L (W z)).val) (F.F (sphereJetPoint J hJ x).val (L (W z)).val)).1 at HH
  rw [hGauge] at HH
  unfold sphereJetNormalizationFunction Ψ
  rw [dif_neg hzn,hz.1,hz.2]
  unfold U
  rw [map_smul]
  exact HH

end
end HomogeneousRanders
