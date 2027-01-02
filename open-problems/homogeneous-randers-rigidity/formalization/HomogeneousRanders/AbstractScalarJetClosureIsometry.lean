import HomogeneousRanders.AbstractScalarJetClosureRealization

/-! The actual smooth point map reconstructed from a limit
unit-jet field has exactly its limiting tangent map.
The proof differentiates the true unit geodesic relation at
time zero. Norm preservation and the local inverse theorem
then give a covering, and simple connectivity makes it a
genuine smooth isometry globally. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [SimplyConnectedSpace M] [CompactSpace M]
  {I : Type v} (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
  (hn : 3≤n) (hK : AbstractAtlasScalarFlag A)
    (τTime : ℝ) (hτPos : 0<τTime)
    (hτAll : ∀ z : AbstractManifoldUnitState A,AbstractAtlasFirstConjugateAt A (fun r=>G.flow r z) τTime)
  (J : AbstractActualUnitJetField A) (hJ : J∈abstractActualUnitJetClosure A)
local notation "P" => abstractActualJetPoint A (by omega : 1≤n) J

set_option linter.unusedSectionVars false in
include G hK τTime hτPos hτAll hJ in
theorem abstractScalarJetPointDerivative (i j : I) (q : (A.chart i).target)
    (hj : P ((A.chart i).symm q.val)∈(A.chart j).source) :
    fderiv ℝ (A.chart j∘P∘(A.chart i).symm) q.val=abstractActualJetLinear A J i j q := by
  let D := fderiv ℝ (A.chart j∘P∘(A.chart i).symm) q.val
  let L := abstractActualJetLinear A J i j q
  let x := (A.chart i).symm q.val
  have hi : x∈(A.chart i).source := (A.chart i).map_target q.property
  have hf := (abstractScalarJetPointContinuousAtSmooth A G hn hK τTime hτPos hτAll J hJ x i j hi hj).2
  rw [show A.chart i x=q.val from (A.chart i).right_inv q.property] at hf
  have hUnit : ∀ u : AbstractGaugeUnit (abstractAtlasGauge A i q),D u.val=L u.val := by
    intro u
    let a := abstractChartUnitState A i q u
    let c := fun t=>abstractStatePosition A i (G.flow t a)
    let d := fun t=>abstractStatePosition A j (G.flow t (J a))
    have h0 : c 0=q.val := by
      change A.chart i (abstractUnitStateBase A (G.flow 0 a))=q.val
      rw [G.initial]
      unfold a
      rw [abstractChartUnitStateBase,(A.chart i).right_inv q.property]
    have hb : abstractUnitStateBase A (G.flow 0 (J a))=P x := by
      rw [G.initial]
      unfold a x
      rw [←abstractActualJetPointEq A (by omega : 1≤n) J hJ,abstractChartUnitStateBase]
    have ha : abstractUnitStateBase A (G.flow 0 a)∈(A.chart i).source := by
      rw [G.initial]
      unfold a
      rw [abstractChartUnitStateBase]
      exact hi
    have hca' := ((abstractAtlasCompleteFlowGlobalGeodesic A G a 0).2 i ha).1
    change HasDerivAt c (abstractStateVelocity A i (G.flow 0 a)) 0 at hca'
    have hca : HasDerivAt c u.val 0 := by
      rw [G.initial] at hca'
      unfold a at hca'
      rw [abstractChartUnitStateVelocity] at hca'
      exact hca'
    have hd' := ((abstractAtlasCompleteFlowGlobalGeodesic A G (J a) 0).2 j (by
      change abstractUnitStateBase A (G.flow 0 (J a))∈(A.chart j).source
      rwa [hb])).1
    change HasDerivAt d (abstractStateVelocity A j (G.flow 0 (J a))) 0 at hd'
    rw [G.initial] at hd'
    have hd : HasDerivAt d (L u.val) 0 := by
      change HasDerivAt d (abstractStateVelocity A j (J (abstractChartUnitState A i q u))) 0 at hd'
      rw [abstractActualJetUnitCoordinate A (by omega : 1≤n) J hJ i j q hj u] at hd'
      exact hd'
    have hD : HasFDerivAt (A.chart j∘P∘(A.chart i).symm) D (c 0) := by
      rw [h0]
      exact (hf.differentiableAt (by simp)).hasFDerivAt
    have hChain := hD.comp_hasDerivAt 0 hca
    have hBase : ContinuousAt (fun t : ℝ=>abstractUnitStateBase A (G.flow t a)) 0 :=
      (abstractUnitStateBaseContinuous A).continuousAt.comp
        (f:=fun t : ℝ=>G.flow t a) (abstractAtlasCompleteFlowContinuous A G a).continuousAt
    have hNear : ∀ᶠ t in nhds 0,abstractUnitStateBase A (G.flow t a)∈(A.chart i).source := by
      apply hBase.eventually
      change (A.chart i).source∈nhds (abstractUnitStateBase A (G.flow 0 a))
      exact (A.chart i).open_source.mem_nhds ha
    have he : ((A.chart j∘P∘(A.chart i).symm)∘c)=ᶠ[nhds 0] d := by
      filter_upwards [hNear] with t ht
      change A.chart j (P ((A.chart i).symm (A.chart i (abstractUnitStateBase A (G.flow t a)))))=
        A.chart j (abstractUnitStateBase A (G.flow t (J a)))
      rw [(A.chart i).left_inv ht,abstractActualJetPointFlow A G (by omega : 1≤n) J hJ]
    exact (hChain.congr_of_eventuallyEq he.symm).unique hd
  apply ContinuousLinearMap.ext
  intro w
  by_cases hw : w=0
  · simp [hw]
  · let N := abstractAtlasGauge A i q
    let u := abstractGaugeNormalize N w (N.positiveN w hw)
    have he : w=N.N w • u.val := (abstractGaugeNormalizeReconstruct N w _).symm
    rw [he,map_smul,map_smul,hUnit u]

include G hK τTime hτPos hτAll hJ in
theorem abstractScalarJetPointLocalHomeomorph :
    IsLocalHomeomorph P := by
  apply abstractMapLocalHomeomorphFromCharts
  intro x
  obtain ⟨i,hi⟩ := A.cover x
  obtain ⟨j,hj⟩ := A.cover (P x)
  let q : (A.chart i).target := ⟨A.chart i x,(A.chart i).map_source hi⟩
  obtain ⟨hc,hs⟩ := abstractScalarJetPointContinuousAtSmooth A G hn hK τTime hτPos hτAll J hJ x i j hi hj
  have hc' : ContinuousAt P ((A.chart i).symm (A.chart i x)) := by
    rw [(A.chart i).left_inv hi]
    exact hc
  have hChart : ContinuousAt (fun r : Vec (Fin n)=>(A.chart i).symm r) (A.chart i x) :=
    ((A.chart i).continuousOn_invFun _ ((A.chart i).map_source hi)).continuousAt
      ((A.chart i).open_target.mem_nhds ((A.chart i).map_source hi))
  have hCont : ContinuousAt (P∘(A.chart i).symm) (A.chart i x) :=
    hc'.comp (f:=fun r : Vec (Fin n)=>(A.chart i).symm r) hChart
  have hI : Injective (fderiv ℝ (A.chart j∘P∘(A.chart i).symm) q.val) := by
    rw [abstractScalarJetPointDerivative A G hn hK τTime hτPos hτAll J hJ i j q (by rw [show (A.chart i).symm q.val=x from (A.chart i).left_inv hi];exact hj)]
    exact abstractScalarJetLinearInjective A hn J hJ i j q (by rw [show (A.chart i).symm q.val=x from (A.chart i).left_inv hi];exact hj)
  exact ⟨A.chart i,A.chart j,hi,hj,hCont,hs.of_le (by simp),hI⟩

include G hK τTime hτPos hτAll hJ in
theorem abstractScalarJetPointHomeomorph :
    ∃ D : M≃ₜ M,∀ x,D x=P x := by
  have hLocal := abstractScalarJetPointLocalHomeomorph A G hn hK τTime hτPos hτAll J hJ
  have hp := compactLocalHomeomorphCovering hLocal
  have hi := coveringSimplyConnectedInjective hp
  have hs : Surjective P := by
    let x := Classical.choice (inferInstance : Nonempty M)
    intro y
    let p : Path (P x) y := PathConnectedSpace.somePath (P x) y
    obtain ⟨L⟩ := coveringPathLiftExists hp p x rfl
    exact ⟨L.endpoint,coverPathLiftEndpoint L⟩
  exact ⟨(Equiv.ofBijective P ⟨hi,hs⟩).toHomeomorphOfContinuousOpen hLocal.continuous hLocal.isOpenMap,fun _=>rfl⟩

include G hK τTime hτPos hτAll hJ in
theorem abstractScalarJetPointIsometry :
    ∃ D : AbstractAtlasIsometry A,∀ x,D.base x=P x := by
  obtain ⟨E,hE⟩ := abstractScalarJetPointHomeomorph A G hn hK τTime hτPos hτAll J hJ
  have hSmooth : AbstractAtlasSmoothMap A E := by
    intro i j q hq hj
    let x := (A.chart i).symm q
    have hi : x∈(A.chart i).source := (A.chart i).map_target hq
    have he : (E:M→M)=P := funext hE
    rw [he] at hj
    unfold abstractIsometryCoordinateMap
    rw [he]
    have h := (abstractScalarJetPointContinuousAtSmooth A G hn hK τTime hτPos hτAll J hJ x i j hi hj).2
    rwa [(A.chart i).right_inv hq] at h
  have hDer : ∀ i j q,∀ hq : q∈(A.chart i).target,
      E ((A.chart i).symm q)∈(A.chart j).source→Injective (fderiv ℝ (abstractIsometryCoordinateMap A E i j) q) := by
    intro i j q hq hj
    let q' : (A.chart i).target := ⟨q,hq⟩
    have hj' : P ((A.chart i).symm q'.val)∈(A.chart j).source := by rw [←hE];exact hj
    unfold abstractIsometryCoordinateMap
    rw [funext hE,abstractScalarJetPointDerivative A G hn hK τTime hτPos hτAll J hJ i j q' hj']
    exact abstractScalarJetLinearInjective A hn J hJ i j q' hj'
  have hInv : AbstractAtlasSmoothMap A E.symm := by
    intro j i r hr hi
    let x := E.symm ((A.chart j).symm r)
    let q := A.chart i x
    have hq : q∈(A.chart i).target := (A.chart i).map_source hi
    have hj : E ((A.chart i).symm q)∈(A.chart j).source := by
      rw [(A.chart i).left_inv hi,E.apply_symm_apply];exact (A.chart j).map_target hr
    let f := abstractIsometryCoordinateMap A E i j
    let L := fderiv ℝ f q
    let B := (LinearEquiv.ofBijective L.toLinearMap ⟨hDer i j q hq hj,(LinearMap.injective_iff_surjective).mp (hDer i j q hq hj)⟩).toContinuousLinearEquiv
    have hf := hSmooth i j q hq hj
    have hd : HasFDerivAt f (B : Vec (Fin n)→L[ℝ]Vec (Fin n)) q := (hf.differentiableAt (by simp)).hasFDerivAt
    let e := hf.toOpenPartialHomeomorph f hd (by simp)
    have he : (e:Vec (Fin n)→Vec (Fin n))=f := hf.toOpenPartialHomeomorph_coe hd (by simp)
    have hqe : q∈e.source := hf.mem_toOpenPartialHomeomorph_source hd (by simp)
    have hfr : f q=r := by
      change A.chart j (E ((A.chart i).symm (A.chart i x)))=r
      rw [(A.chart i).left_inv hi]
      rw [E.apply_symm_apply,(A.chart j).right_inv hr]
    have hre : r∈e.target := by rw [←hfr,←he];exact e.map_source hqe
    have hInv' : ContDiffAt ℝ ∞ e.symm r := by rw [←hfr];exact hf.to_localInverse hd (by simp)
    have h0 : e.symm r=q := by rw [←hfr,←he,e.left_inv hqe]
    have hNearChart : ∀ᶠ r' in nhds r,E ((A.chart i).symm (e.symm r'))∈(A.chart j).source := by
      have hIC := ((A.chart i).continuousOn_invFun q hq).continuousAt ((A.chart i).open_target.mem_nhds hq)
      rw [←h0] at hIC
      have hcc := E.continuous.continuousAt.comp (hIC.comp hInv'.continuousAt)
      apply hcc.eventually
      change (A.chart j).source∈nhds (E ((A.chart i).symm (e.symm r)))
      rw [h0]
      exact (A.chart j).open_source.mem_nhds hj
    apply hInv'.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hre,(A.chart j).open_target.mem_nhds hr,
      hInv'.continuousAt.eventually (by rw [h0];exact (A.chart i).open_target.mem_nhds hq),
      hNearChart] with r' hrt hrj hri hNear
    have hEq : f (e.symm r')=r' := by rw [←he];exact e.right_inv hrt
    -- The actual inverse homeomorphism agrees in the local charts.
    have hPt : E ((A.chart i).symm (e.symm r'))=(A.chart j).symm r' := by
      change A.chart j (E ((A.chart i).symm (e.symm r')))=r' at hEq
      exact ((A.chart j).left_inv hNear).symm.trans
        (congrArg (fun t : Vec (Fin n)=>(A.chart j).symm t) hEq)
    unfold abstractIsometryCoordinateMap
    rw [Function.comp_apply,Function.comp_apply,←hPt,E.symm_apply_apply,(A.chart i).right_inv hri]
  let D : AbstractAtlasIsometry A :=
    ⟨E,hSmooth,hInv,by
      intro i j q w hq hj
      let q' : (A.chart i).target := ⟨q,hq⟩
      have hj' : P ((A.chart i).symm q'.val)∈(A.chart j).source := by rw [←hE];exact hj
      unfold abstractIsometryCoordinateMap
      rw [funext hE,abstractScalarJetPointDerivative A G hn hK τTime hτPos hτAll J hJ i j q' hj']
      exact abstractScalarJetGaugePreserving A hn J hJ i j q' hj' w⟩
  exact ⟨D,hE⟩

end
end HomogeneousRanders
