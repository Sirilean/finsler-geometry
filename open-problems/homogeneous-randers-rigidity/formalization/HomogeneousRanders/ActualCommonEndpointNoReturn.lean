import HomogeneousRanders.ActualCollapseInteriorChart

/-! Close the actual common-endpoint geometric chain. Both signs
of the true radial exponential have the required zero-local
inverse; the actual terminal direction map gives the reversed
collar and the quotient is locally homeomorphic at every point.
The sphere covering theorem then excludes every positive return
at or before the common first conjugate time. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set

theorem actualRadialExpContinuous {n : ℕ} (hn : 2≤n)
    (F : SphereMetric (Fin (n+1))) (hAtlas : HasAtlas (ι:=Fin (n+1)) n)
    (P : ActualUnitFlowFamily F hAtlas) (x : Vec (Fin (n+1))) (hx : OnSphere x) :
    Continuous (actualRadialExp P x hx) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  by_cases hv : v.val=0
  · obtain ⟨ε,hε,hE⟩ := actualBoundaryZeroExponentialOpen (by omega : 1<n) F hAtlas x hx 1
      (by norm_num) P.A P.smoothA P.compactA P.registerA P.flow P.initial P.solution P.unitInvariant
    let U : Set (collapseTangentSubmodule x) := {w | F.F x w.val<ε}
    have hU : IsOpen U := isOpen_lt (actualBoundaryTangentNormContinuous (by omega) F hAtlas x hx) continuous_const
    have hvU : v∈U := by change F.F x v.val<ε;rw [hv,F.zero x hx];exact hε
    have hc : ContinuousOn (actualRadialExp P x hx) U :=
      continuousOn_iff_continuous_restrict.mpr hE.continuous
    exact (hc v hvU).continuousAt (hU.mem_nhds hvU)
  · exact IsInducing.subtypeVal.continuousAt_iff.mpr (actualRadialExpSmoothAwayZero P x hx v hv).continuousAt

theorem actualFixedCommonEndpointNoReturn {n : ℕ} (hn : 2≤n)
    (F : SphereMetric (Fin (n+1))) (hflag : ScalarFlag n F)
    (P : ActualUnitFlowFamily F hflag.1) (x z : Vec (Fin (n+1)))
    (hx : OnSphere x) (hz : OnSphere z) (T : ℝ) (hT : 0<T)
    (hCommon : ∀ u : BoundaryUnitIndicatrix F x,
      FirstConjugateAt n F (fun r=>(P.flow (x,u.val) r).1) T ∧ (P.flow (x,u.val) T).1=z) :
    ∀ u : BoundaryUnitIndicatrix F x,∀ t,0<t→t≤T→(P.flow (x,u.val) t).1≠x := by
  obtain ⟨hbij,hback⟩ := actualCommonTerminalVelocityBijection hn F hflag P x z hx hz T hCommon
  obtain ⟨L,hL⟩ := P.smoothA.lipschitzWith_of_hasCompactSupport P.compactA (by simp)
  have hgroup := boundaryActualFlowGroupLaw P.A L hL P.flow P.initial P.solution
  obtain ⟨ε,hε,hRev⟩ := actualBoundaryZeroExponentialOpen (by omega : 1<n) F hflag.1 z hz (-1)
    (by norm_num) P.A P.smoothA P.compactA P.registerA P.flow P.initial P.solution P.unitInvariant
  obtain ⟨hB,hLocal⟩ := actualBoundaryFlowCollapsedLocalHomeomorph (by omega : 1≤n)
    F hflag.1 x z hx hz T ε hT hε P.flow P.unitInvariant P.initial hgroup
    (fun u=>(hCommon u).2) hback (actualRadialExpContinuous hn F hflag.1 P x hx) hRev
    (fun hB=>actualCollapsedInteriorLocalHomeomorph hn F hflag P x hx T hT (fun u=>(hCommon u).1) hB)
  let ex := fun v : ActualFinslerRadiusBall F x T=>actualRadialExp P x hx ⟨v.val,v.property.1⟩
  have hNo := actualFinslerCollapseNoReturn (by omega : 2≤n) F hflag.1 x hx hT ex hB hLocal
  intro u t ht htT
  let v : Vec (Fin (n+1)) := t • u.val
  have hv : Tangent x v := tangentScaled x u.val t u.property.1
  have hFt : F.F x v=t := by unfold v;rw [F.posHomogeneous _ _ _ hx u.property.1 ht,u.property.2,mul_one]
  let w : ActualFinslerRadiusBall F x T:=⟨v,hv,by rwa [hFt]⟩
  have hN : v≠0 := by intro he;rw [he,F.zero x hx] at hFt;linarith
  have h := hNo w hN
  have h0 : (ex (actualFinslerBallOrigin F x hx hT)).val=x := by
    exact congrArg Subtype.val (actualBoundaryRadialFlowEndpointZero F x hx 1 P.flow P.unitInvariant _ rfl)
  have hFpos : 0<F.F x v := by rwa [hFt]
  have hEx : (ex w).val=(P.flow (x,u.val) t).1 := by
    change (actualBoundaryRadialFlowEndpoint F x hx 1 P.flow P.unitInvariant ⟨v,hv⟩).val=_
    rw [actualBoundaryRadialFlowEndpointPositive F x hx 1 P.flow P.unitInvariant _ hFpos,
      one_mul,hFt]
    have hn := boundaryNormalizeScale F x hx u t ht hFpos
    rw [hn]
  intro hret
  exact h (Subtype.ext (hEx.trans (hret.trans h0.symm)))


theorem actualCommonFirstTimeNoReturnAtBase {n : ℕ} (hn : 3≤n)
    (F : SphereMetric (Fin (n+1))) (hflag : ScalarFlag n F)
    (P : ActualUnitFlowFamily F hflag.1) (x : Vec (Fin (n+1))) (hx : OnSphere x) :
    ∃ T>0,∃ z : Vec (Fin (n+1)),OnSphere z ∧
      ∀ u : BoundaryUnitIndicatrix F x,
        FirstConjugateAt n F (fun r=>(P.flow (x,u.val) r).1) T ∧
        (P.flow (x,u.val) T).1=z ∧
        ∀ t,0<t→t≤T→(P.flow (x,u.val) t).1≠x := by
  obtain ⟨T,hT,z,hz,hCommon⟩ := actualCommonFirstTimeEndpointAtBase hn F hflag P x hx
  exact ⟨T,hT,z,hz,fun u=>⟨(hCommon u).1,(hCommon u).2,
    actualFixedCommonEndpointNoReturn (by omega) F hflag P x z hx hz T hT hCommon u⟩⟩

end
end HomogeneousRanders
