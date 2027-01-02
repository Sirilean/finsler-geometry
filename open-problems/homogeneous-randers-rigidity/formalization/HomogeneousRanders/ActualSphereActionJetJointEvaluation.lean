import HomogeneousRanders.ActualSphereActionJetCompactGroupSpace

/-! Joint continuity of the actual sphere action in the compact
pointwise-jet topology. The nonzero radial chart expression uses
the jet at one fixed center, the true gauge, and the true
joint continuous autonomous flow. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped BigOperators ContDiff

abbrev ActualSphereJetClosureType {n:ℕ} (F:SphereMetric (Fin (n+1))) :=
  {J:SphereJetField n // J∈actualIsometryJetClosure F}

def actualSphereJetEvaluation {n:ℕ} {F:SphereMetric (Fin (n+1))}
    (p:ActualSphereJetClosureType F×RoundSphereType n):RoundSphereType n:=
  sphereJetPoint p.1.val p.1.property p.2

theorem sphereJetLinear_jointContinuous {n:ℕ} (x:RoundSphereType n):
    Continuous (fun p:SphereJetField n×Vec (Fin (n+1))=>sphereJetLinear p.1 x p.2):=by
  simp only [sphereJetLinear_apply]
  exact continuous_finset_sum _ fun i hi=>
    ((continuous_apply i).comp continuous_snd).smul
      ((continuous_apply i).comp (continuous_snd.comp ((continuous_apply x).comp continuous_fst)))

theorem actualSphereJetEvaluation_continuous {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F):
    Continuous (actualSphereJetEvaluation (F:=F)):=by
  apply continuous_iff_continuousAt.mpr
  intro p
  let y:=p.2
  obtain ⟨x,v,hv,hy,hNC⟩:=actualSphereActionNonzeroRadialCenter hn P hShort y
  have hloc:=actualSphereActionProjectedRadialLocalInverse P x v hv hNC
  rw [hy] at hloc
  obtain ⟨g,hg,hg0,hginv⟩ := hloc
  let Q:=actualBoundaryProjection y.val y.property
  let W:=fun z:RoundSphereType n=>g (Q z.val)
  have hQ0:Q y.val=0:=actualBoundaryProjectionBaseZero y.val y.property
  have hW0:W y=v:=by simp [W,hQ0,hg0]
  have hW:ContinuousAt W y:=by
    have h : ContinuousAt g (Q y.val) := by rw [hQ0]; exact hg.continuousAt
    exact h.comp (f:=fun z:RoundSphereType n => Q z.val) (Q.continuous.comp continuous_subtype_val).continuousAt
  have hE:∀ᶠ z in nhds y,actualRadialExp P x.val x.property (W z)=z:=hginv
  let R:=fun z:RoundSphereType n=>F.F x.val (W z).val
  have hR:ContinuousAt R y:=(actualBoundaryTangentNormContinuous (by omega) F hAtlas x.val x.property).continuousAt.comp hW
  have hRpos:0<R y:=by rw [show R y=F.F x.val v.val from congrArg (fun w:collapseTangentSubmodule x.val=>F.F x.val w.val) hW0];exact F.positive _ _ x.property v.property hv
  let U:=fun b:ActualSphereJetClosureType F×RoundSphereType n=>
    (sphereJetValue b.1.val x,(R b.2)⁻¹ • sphereJetLinear b.1.val x (W b.2).val)
  have hs : ContinuousAt Prod.snd p := continuous_snd.continuousAt
  have hrp := hR.comp hs
  have hwv := continuous_subtype_val.continuousAt.comp (hW.comp hs)
  have hjv := (continuous_subtype_val.comp continuous_fst).continuousAt (x:=p)
  have hlin := (sphereJetLinear_jointContinuous x).continuousAt.comp (hjv.prodMk hwv)
  have hU:ContinuousAt U p:=by
    exact ((sphereJetValue_continuous x).continuousAt.comp hjv).prodMk ((hrp.inv₀ hRpos.ne').smul hlin)
  have hFlow:=actualSphereActionJointSmoothFlow P.A P.smoothA P.compactA P.flow P.initial P.solution
  let V:=fun b:ActualSphereJetClosureType F×RoundSphereType n=>(P.flow (U b) (R b.2)).1
  have hV:ContinuousAt V p:=continuous_fst.continuousAt.comp
    (hFlow.continuous.continuousAt.comp (hrp.prodMk hU))
  have hEp:∀ᶠ b in nhds p,actualRadialExp P x.val x.property (W b.2)=b.2:=
    continuous_snd.continuousAt.eventually hE
  have hRp:∀ᶠ b in nhds p,0<R b.2:=hrp.eventually (lt_mem_nhds hRpos)
  have hEq:(fun b=>(actualSphereJetEvaluation b).val)=ᶠ[nhds p] V:=by
    filter_upwards [hEp,hRp] with b hb hbr
    have h:=sphereJetRadialEquivariance P b.1.val b.1.property x (W b.2)
    rw [hb] at h
    let L:=sphereJetTangentMap b.1.val b.1.property x
    have hGauge:F.F (sphereJetPoint b.1.val b.1.property x).val (L (W b.2)).val=R b.2:=
      (actualIsometryJetClosure_preservesGauge b.1.val b.1.property x (W b.2).val (W b.2).property).2
    have H:=congrArg Subtype.val h
    unfold actualRadialExp at H
    rw [actualBoundaryRadialFlowEndpointPositive F _ _ 1 P.flow P.unitInvariant (L (W b.2)) (by rwa [hGauge]),one_mul] at H
    change _ = (P.flow ((sphereJetPoint b.1.val b.1.property x).val, (F.F (sphereJetPoint b.1.val b.1.property x).val (L (W b.2)).val)⁻¹ • (L (W b.2)).val) (F.F (sphereJetPoint b.1.val b.1.property x).val (L (W b.2)).val)).1 at H
    rw [hGauge] at H
    exact H
  exact tendsto_subtype_rng.mpr (show ContinuousAt (fun b => (actualSphereJetEvaluation b).val) p from hV.congr_of_eventuallyEq hEq)

end
end HomogeneousRanders
