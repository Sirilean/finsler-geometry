import HomogeneousRanders.AbstractActualFlowPicardIdentification

/-! Actual coordinate C¹ representation of a fixed short-time flow.
The initial and final chart may be arbitrary: local tangent
transition derivatives transform the true Picard family. The
local formula also proves continuity of the actual state flow. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))

theorem abstractStatePhaseCoordinatesContinuousAt (i : I) (x : AbstractManifoldUnitState A)
    (hx : abstractUnitStateBase A x∈(A.chart i).source) :
    ContinuousAt (abstractStatePhaseCoordinates A i) x := by
  have hpos := ((A.chart i).continuousOn_toFun _ hx).continuousAt
    ((A.chart i).open_source.mem_nhds hx)
  have hvel := (abstractTangentCoordinateVelocityContinuousOn A i x.val hx).continuousAt
    (((A.chart i).open_source.preimage (abstractTangentBaseContinuous A)).mem_nhds hx)
  exact (hpos.comp (abstractUnitStateBaseContinuous A).continuousAt).prodMk
    (hvel.comp continuous_subtype_val.continuousAt)

def abstractTangentPhaseTransition (i j : I) (z : AbstractChartPhase n) : AbstractChartPhase n :=
  let a := abstractChartTransition A i j
  (a z.1,fderiv ℝ a z.1 z.2)

theorem abstractTangentPhaseTransitionSmooth (i j : I) (z : AbstractChartPhase n)
    (h1 : z.1∈(A.chart i).target)
    (h2 : (A.chart i).symm z.1∈(A.chart j).source) :
    ContDiffAt ℝ ∞ (abstractTangentPhaseTransition A i j) z := by
  have _hausdorff : T2Space M := inferInstance
  have ha := A.transitionSmooth i j z.1 h1 h2
  exact (ha.comp z contDiffAt_fst).prodMk
    (((ha.fderiv_right (by simp)).comp z contDiffAt_fst).clm_apply contDiffAt_snd)

theorem abstractStatePhaseTransition (i j : I) (x : AbstractManifoldUnitState A)
    (hi : abstractUnitStateBase A x∈(A.chart i).source)
    (hj : abstractUnitStateBase A x∈(A.chart j).source) :
    abstractStatePhaseCoordinates A j x=
      abstractTangentPhaseTransition A i j (abstractStatePhaseCoordinates A i x) := by
  apply Prod.ext
  · change A.chart j (abstractUnitStateBase A x)=
      A.chart j ((A.chart i).symm (A.chart i (abstractUnitStateBase A x)))
    rw [(A.chart i).left_inv hi]
  · exact abstractTangentCoordinateTransition A x.val i j hi hj

theorem abstractActualFlowOneChartC1
    (i : I) (t : ℝ) (x : AbstractManifoldUnitState A)
    (hx : abstractUnitStateBase A x∈(A.chart i).source)
    (hy : abstractUnitStateBase A (G.flow t x)∈(A.chart i).source)
    (F : AbstractChartPhase n→AbstractChartPhase n)
    (hF : ContDiffAt ℝ 1 F (abstractStatePhaseCoordinates A i x))
    (hEq : ∀ᶠ y in nhds x,abstractUnitStateBase A (G.flow t y)∈(A.chart i).source ∧
      abstractStatePhaseCoordinates A i (G.flow t y)=F (abstractStatePhaseCoordinates A i y)) :
    AbstractActualFlowC1At A G t x := by
  have hPhi : ContinuousAt (fun y=>F (abstractStatePhaseCoordinates A i y)) x :=
    hF.continuousAt.comp (abstractStatePhaseCoordinatesContinuousAt A i x hx)
  have hcont : ContinuousAt (G.flow t) x := by
    let W := {y : AbstractManifoldUnitState A |
       abstractUnitStateBase A (G.flow t y)∈(A.chart i).source ∧
       abstractStatePhaseCoordinates A i (G.flow t y)=F (abstractStatePhaseCoordinates A i y)}
    have hxW : x∈W := hEq.self_of_nhds
    have hW : W∈nhds x := hEq
    let T : W→AbstractTangentChartDomain A i := fun y=>
      (⟨(F (abstractStatePhaseCoordinates A i y.val)).1,
        by rw [←y.property.2];exact (A.chart i).map_source y.property.1⟩,
       (F (abstractStatePhaseCoordinates A i y.val)).2)
    have hTc : ContinuousAt T (⟨x,hxW⟩ : W) := by
      have hh := hPhi.comp (continuous_subtype_val.continuousAt (x:=(⟨x,hxW⟩ : W)))
      exact ((continuous_fst.continuousAt.comp hh).codRestrict (fun y : W => (T y).1.property)).prodMk
        (continuous_snd.continuousAt.comp hh)
    have hT : ∀ y : W,abstractTangentChartMap A i (T y)=(G.flow t y.val).val := by
      intro y
      have hr : (G.flow t y.val).val∈range (abstractTangentChartMap A i) := by
        rw [abstractTangentChartRange]
        exact y.property.1
      obtain ⟨z,hz⟩ := hr
      have hq : (T y).1=z.1 := by
        apply Subtype.ext
        change (F (abstractStatePhaseCoordinates A i y.val)).1=z.1.val
        rw [←y.property.2]
        change A.chart i (abstractTangentBase A (G.flow t y.val).val)=z.1.val
        rw [←hz]
        exact (A.chart i).right_inv z.1.property
      have hv : (T y).2=z.2 := by
        change (F (abstractStatePhaseCoordinates A i y.val)).2=z.2
        rw [←y.property.2]
        change abstractTangentCoordinateVelocity A i (G.flow t y.val).val=z.2
        rw [←hz,abstractTangentCoordinateVelocitySame]
      rw [Prod.ext hq hv,hz]
    have hTc' : ContinuousAt (fun y : W=>
        (⟨abstractTangentChartMap A i (T y),by rw [hT y];exact (G.flow t y.val).property⟩ :
          AbstractManifoldUnitState A)) ⟨x,hxW⟩ :=
      (((abstractTangentChartMapContinuous A i).continuousAt.comp hTc).codRestrict (fun y : W => by change abstractTangentNorm A (abstractTangentChartMap A i (T y))=1; rw [hT y];exact (G.flow t y.val).property))
    have he : W.restrict (G.flow t)=(fun y : W=>⟨abstractTangentChartMap A i (T y),
        by rw [hT y];exact (G.flow t y.val).property⟩) := by
      funext y;exact Subtype.ext (hT y).symm
    have hcw : ContinuousWithinAt (G.flow t) W x := by
      rw [continuousWithinAt_iff_continuousAt_restrict _ hxW,he]
      exact hTc'
    exact hcw.continuousAt hW
  refine ⟨hcont,?_⟩
  intro j k hj hk
  let a := abstractTangentPhaseTransition A j i
  let b := abstractTangentPhaseTransition A i k
  have ha := abstractTangentPhaseTransitionSmooth A j i (abstractStatePhaseCoordinates A j x)
    ((A.chart j).map_source hj)
    (by change (A.chart j).symm (A.chart j (abstractUnitStateBase A x))∈_;rw [(A.chart j).left_inv hj];exact hx)
  have h0 : a (abstractStatePhaseCoordinates A j x)=abstractStatePhaseCoordinates A i x :=
    (abstractStatePhaseTransition A j i x hj hx).symm
  have h1 : F (abstractStatePhaseCoordinates A i x)=abstractStatePhaseCoordinates A i (G.flow t x) :=
    hEq.self_of_nhds.2.symm
  have hb := abstractTangentPhaseTransitionSmooth A i k (abstractStatePhaseCoordinates A i (G.flow t x))
    ((A.chart i).map_source hy)
    (by change (A.chart i).symm (A.chart i (abstractUnitStateBase A (G.flow t x)))∈_;
        rw [(A.chart i).left_inv hy];exact hk)
  refine ⟨b ∘ F ∘ a,?_,?_⟩
  · have ha' := ha.of_le (by simp : (1:WithTop ℕ∞)≤∞)
    rw [←h0] at hF
    have hfa := hF.comp _ ha'
    rw [←h1,←h0] at hb
    exact (hb.of_le (by simp : (1:WithTop ℕ∞)≤∞)).comp (f:=F ∘ a) _ hfa
  · have hnearJ := (abstractUnitStateBaseContinuous A).continuousAt.eventually
      ((A.chart j).open_source.mem_nhds hj)
    have hnearI := (abstractUnitStateBaseContinuous A).continuousAt.eventually
      ((A.chart i).open_source.mem_nhds hx)
    have hnearK := ((abstractUnitStateBaseContinuous A).continuousAt.comp hcont).eventually
      ((A.chart k).open_source.mem_nhds hk)
    filter_upwards [hEq,hnearJ,hnearI,hnearK] with y hy hyj hyi hyk
    change abstractStatePhaseCoordinates A k (G.flow t y)=b (F (a (abstractStatePhaseCoordinates A j y)))
    unfold a b
    rw [←abstractStatePhaseTransition A j i y hyj hyi,←hy.2,
      ←abstractStatePhaseTransition A i k (G.flow t y) hy.1 hyk]

end
end HomogeneousRanders
