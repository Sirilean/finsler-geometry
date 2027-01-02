import HomogeneousRanders.AbstractCoverStateHomeomorph

/-! The complete actual geodesic flow of the homogeneous base
lifts to the genuine pulled-back smooth Finsler atlas. The
topological lifted state is identified with the actual upstairs
unit tangent state, and its coordinate equations are precisely
the downstairs canonical equations. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v w
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
  {E : Type w} [TopologicalSpace E] [T2Space E] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I) (p : E→M) (hLocal : IsLocalHomeomorph p)
local notation "B" => abstractPullbackFinslerAtlas A p hLocal

theorem abstractCoverUnitCoordinates (j : AbstractCoverAtlasIndex A p)
    (z : AbstractManifoldUnitState B) (hj : abstractUnitStateBase B z∈((B).chart j).source) :
    abstractStatePosition B j z=abstractStatePosition A j.i (abstractCoverUnitDown A p hLocal z) ∧
    abstractStateVelocity B j z=abstractStateVelocity A j.i (abstractCoverUnitDown A p hLocal z) := by
  have h : z.val∈range (abstractTangentChartMap B j) := by rw [abstractTangentChartRange];exact hj
  obtain ⟨u,hu⟩ := h
  constructor
  · change abstractCoverAtlasChart A p j (abstractUnitStateBase B z)=
      A.chart j.i (abstractUnitStateBase A (abstractCoverUnitDown A p hLocal z))
    rw [abstractCoverAtlasChartForward A p j]
    exact congrArg (A.chart j.i) (abstractCoverTangentDownBase A p hLocal z.val).symm
  · unfold abstractStateVelocity abstractCoverUnitDown
    change abstractTangentCoordinateVelocity B j z.val=
      abstractTangentCoordinateVelocity A j.i (abstractCoverTangentDown A p hLocal z.val)
    rw [←hu,abstractTangentCoordinateVelocitySame]
    change u.2=abstractTangentCoordinateVelocity A j.i
      (abstractTangentChartMap A j.i (⟨u.1.val,abstractCoverAtlasChartTarget A p j u.1.val u.1.property⟩,u.2))
    rw [abstractTangentCoordinateVelocitySame]

theorem abstractCoverAtlasGeoAt (c : ℝ→AbstractManifoldUnitState B) (t : ℝ)
    (hc : ContinuousAt c t)
    (hd : AbstractAtlasGeodesicAt A (abstractCoverUnitDown A p hLocal ∘ c) t) :
    AbstractAtlasGeodesicAt B c t := by
  refine ⟨hc,?_⟩
  intro j hj
  have hi : abstractUnitStateBase A (abstractCoverUnitDown A p hLocal (c t))∈(A.chart j.i).source := by
    change abstractTangentBase A (abstractCoverTangentDown A p hLocal (c t).val) ∈ (A.chart j.i).source
    rw [abstractCoverTangentDownBase,congrFun j.over (abstractTangentBase B (c t).val)]
    exact hj.2
  obtain ⟨hq,hv⟩ := hd.2 j.i hi
  have hnear : ∀ᶠ r in nhds t,abstractUnitStateBase B (c r)∈((B).chart j).source :=
    ((abstractUnitStateBaseContinuous B).continuousAt.comp hc).eventually
      (((B).chart j).open_source.mem_nhds hj)
  have hQ : (fun r=>abstractStatePosition B j (c r))=ᶠ[nhds t]
      (fun r=>abstractStatePosition A j.i (abstractCoverUnitDown A p hLocal (c r))) := by
    filter_upwards [hnear] with r hr
    exact (abstractCoverUnitCoordinates A p hLocal j (c r) hr).1
  have hV : (fun r=>abstractStateVelocity B j (c r))=ᶠ[nhds t]
      (fun r=>abstractStateVelocity A j.i (abstractCoverUnitDown A p hLocal (c r))) := by
    filter_upwards [hnear] with r hr
    exact (abstractCoverUnitCoordinates A p hLocal j (c r) hr).2
  have hq' := hq.congr_of_eventuallyEq hQ
  have hv' := hv.congr_of_eventuallyEq hV
  simp only [Function.comp_apply] at hq' hv'
  rw [←hV.eq_of_nhds] at hq'
  rw [←hQ.eq_of_nhds,←hV.eq_of_nhds] at hv'
  exact ⟨hq',hv'⟩

theorem abstractCoverAtlasCompleteFlow (hp : IsCoveringMap p)
    (G : AbstractActualCompleteFlow (AbstractAtlasGeo A)) :
    Nonempty (AbstractActualCompleteFlow (AbstractAtlasGeo B)) := by
  let H := abstractCoverUnitFibreProductHomeomorph A p hLocal
  let P := abstractPullbackStateProjection p (abstractUnitStateBase A)
  obtain ⟨L⟩ := abstractCompletePullbackStateFlow (q:=p)
    (G:=G) (hcont:=abstractAtlasCompleteFlowContinuous A G)
    (abstractUnitStateBase A) (abstractUnitStateBaseContinuous A) hp
  let F := fun t z=>H.symm (L.flow t (H z))
  refine ⟨⟨F,?_,?_,L.radius,L.positive,?_⟩⟩
  · intro z
    change H.symm (L.flow 0 (H z))=z
    rw [L.initial,H.symm_apply_apply]
  · intro s t z
    change H.symm (L.flow (s+t) (H z))=
      H.symm (L.flow s (H (H.symm (L.flow t (H z)))))
    rw [H.apply_symm_apply,L.groupLaw]
  · intro t z
    let c := fun r=>F (t+r) z
    have hL := L.actualAtEveryTime t (H z)
    have hEq : (abstractCoverUnitDown A p hLocal ∘ c)=
        P ∘ (fun r=>L.flow (t+r) (H z)) := by
      funext r
      change (abstractCoverUnitFibreProduct A p hLocal
        (H.symm (L.flow (t+r) (H z)))).val.2=(L.flow (t+r) (H z)).val.2
      exact congrArg Prod.snd (congrArg Subtype.val (H.apply_symm_apply _))
    have hc : ContinuousOn c (Ioo (-L.radius) L.radius) :=
      H.symm.continuous.comp_continuousOn hL.1
    have hd : AbstractAtlasGeo A L.radius (abstractCoverUnitDown A p hLocal ∘ c) := by
      rw [hEq]
      exact hL.2
    intro r hr
    exact abstractCoverAtlasGeoAt A p hLocal c r
      ((hc r hr).continuousAt (isOpen_Ioo.mem_nhds hr)) (hd r hr)

theorem abstractHomogeneousCoverActualComplete (hn : 1≤n)
    (hH : AbstractAtlasHomogeneous A) (x₀ : M) (hp : IsCoveringMap p) :
    Nonempty (AbstractActualCompleteFlow
      (AbstractAtlasGeo (abstractPullbackFinslerAtlas A p (abstractCoveringLocalHomeomorph hp)))) := by
  obtain ⟨G⟩ := abstractAtlasHomogeneousComplete A hn hH x₀
  exact abstractCoverAtlasCompleteFlow A p (abstractCoveringLocalHomeomorph hp) hp G

end
end HomogeneousRanders
