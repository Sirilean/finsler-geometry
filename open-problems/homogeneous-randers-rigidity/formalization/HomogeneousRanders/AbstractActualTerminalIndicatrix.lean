import HomogeneousRanders.AbstractActualAngularTimeEndpoint

/-! At both positive and negative pi the actual angular endpoint
is constant. The actual flow group law therefore identifies the
two entire unit tangent indicatrices by mutually inverse
continuous maps. This avoids requiring an auxiliary manifold
invariance-of-domain assertion for the terminal velocity. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))

theorem abstractChartUnitStateBase (i : I) (q : (A.chart i).target)
    (u : AbstractGaugeUnit (abstractAtlasGauge A i q)) :
    abstractUnitStateBase A (abstractChartUnitState A i q u)=(A.chart i).symm q.val := by
  have _haus : T2Space M := inferInstance
  rfl

theorem abstractChartUnitStateVelocity (i : I) (q : (A.chart i).target)
    (u : AbstractGaugeUnit (abstractAtlasGauge A i q)) :
    abstractStateVelocity A i (abstractChartUnitState A i q u)=u.val := by
  have _haus : T2Space M := inferInstance
  exact abstractTangentCoordinateVelocitySame A i (q,u.val)

theorem abstractChartUnitStateInjective (i : I) (q : (A.chart i).target) :
    Injective (abstractChartUnitState A i q) := by
  intro u w h
  apply Subtype.ext
  exact (abstractChartUnitStateVelocity A i q u).symm.trans
    ((congrArg (abstractStateVelocity A i) h).trans (abstractChartUnitStateVelocity A i q w))

def abstractChartReadUnit (i : I) (q : (A.chart i).target)
    (z : AbstractManifoldUnitState A)
    (hz : abstractUnitStateBase A z=(A.chart i).symm q.val) :
    AbstractGaugeUnit (abstractAtlasGauge A i q) :=
  ⟨abstractStateVelocity A i z,by
    have hi : abstractUnitStateBase A z∈(A.chart i).source := by
      rw [hz];exact (A.chart i).map_target q.property
    have h := abstractAtlasUnitCoordinateNorm A i z hi
    unfold abstractStatePosition at h
    rw [hz,(A.chart i).right_inv q.property] at h
    exact h⟩

theorem abstractChartReadUnitReconstruct (i : I) (q : (A.chart i).target)
    (z : AbstractManifoldUnitState A)
    (hz : abstractUnitStateBase A z=(A.chart i).symm q.val) :
    abstractChartUnitState A i q (abstractChartReadUnit A i q z hz)=z := by
  apply abstractUnitStateChartCoordinatesUnique A i
  · rw [abstractChartUnitStateBase];exact (A.chart i).map_target q.property
  · rw [hz];exact (A.chart i).map_target q.property
  · unfold abstractStatePosition
    rw [abstractChartUnitStateBase,hz]
  · rw [abstractChartUnitStateVelocity];rfl

theorem abstractActualRadialInitialUnit (i : I) (q : (A.chart i).target)
    (u₀ u : AbstractGaugeUnit (abstractAtlasGauge A i q)) :
    abstractActualRadialInitial A i q u₀ u.val=abstractChartUnitState A i q u := by
  have _haus : T2Space M := inferInstance
  have hu : u.val≠0 := by intro h;have he:=u.property;rw [h,(abstractAtlasGauge A i q).zeroN] at he;norm_num at he
  unfold abstractActualRadialInitial
  rw [dif_neg hu]
  congr 1
  apply Subtype.ext
  change ((abstractAtlasGauge A i q).N u.val)⁻¹ • u.val=u.val
  rw [u.property,inv_one,one_smul]

theorem abstractActualIndicatrixTimeCommon (hn : 2≤n) (hK : AbstractAtlasConstantFlag A 1)
    (i : I) (q : (A.chart i).target) (T : ℝ) (hT : Real.sin T=0) :
    ∃ y : M,∀ u : AbstractGaugeUnit (abstractAtlasGauge A i q),
      abstractUnitStateBase A (G.flow T (abstractChartUnitState A i q u))=y := by
  let u₀ := Classical.choice (abstractGaugeUnitNonempty (by omega : 1≤n) (abstractAtlasGauge A i q))
  obtain ⟨y,hy⟩ := abstractActualAngularTimeEndpointCommon A G i q u₀ T hn hK hT
  refine ⟨y,?_⟩
  intro u
  have hu : u.val≠0 := by intro h;have he:=u.property;rw [h,(abstractAtlasGauge A i q).zeroN] at he;norm_num at he
  have h := hy u.val hu
  unfold abstractActualAngularTimeEndpoint at h
  rwa [abstractActualRadialInitialUnit A i q u₀ u] at h

theorem abstractActualTerminalIndicatrixHomeomorph (hn : 2≤n)
    (hK : AbstractAtlasConstantFlag A 1)
    (i : I) (q : (A.chart i).target) :
    ∃ j : I,∃ p : (A.chart j).target,
      ∃ H : AbstractGaugeUnit (abstractAtlasGauge A i q) ≃ₜ AbstractGaugeUnit (abstractAtlasGauge A j p),
      (∀ u,abstractChartUnitState A j p (H u)=G.flow Real.pi (abstractChartUnitState A i q u)) ∧
      (∀ w,abstractChartUnitState A i q (H.symm w)=G.flow (-Real.pi) (abstractChartUnitState A j p w)) := by
  obtain ⟨y,hy⟩ := abstractActualIndicatrixTimeCommon A G hn hK i q Real.pi Real.sin_pi
  obtain ⟨j,hj⟩ := A.cover y
  let p : (A.chart j).target := ⟨A.chart j y,(A.chart j).map_source hj⟩
  have hp : (A.chart j).symm p.val=y := (A.chart j).left_inv hj
  have hf : ∀ u,abstractUnitStateBase A (G.flow Real.pi (abstractChartUnitState A i q u))=
      (A.chart j).symm p.val := fun u=> (hy u).trans hp.symm
  let f := fun u=>abstractChartReadUnit A j p (G.flow Real.pi (abstractChartUnitState A i q u)) (hf u)
  have hfEq : ∀ u,abstractChartUnitState A j p (f u)=G.flow Real.pi (abstractChartUnitState A i q u) :=
    fun u=>abstractChartReadUnitReconstruct A j p _ (hf u)
  obtain ⟨x,hx⟩ := abstractActualIndicatrixTimeCommon A G hn hK j p (-Real.pi)
    (by rw [Real.sin_neg,Real.sin_pi,neg_zero])
  have hxval : x=(A.chart i).symm q.val := by
    let u := Classical.choice (abstractGaugeUnitNonempty (by omega : 1≤n) (abstractAtlasGauge A i q))
    rw [←hx (f u),hfEq,←G.groupLaw (-Real.pi) Real.pi,neg_add_cancel,G.initial]
    rfl
  have hg : ∀ w,abstractUnitStateBase A (G.flow (-Real.pi) (abstractChartUnitState A j p w))=
      (A.chart i).symm q.val := fun w=>(hx w).trans hxval
  let g := fun w=>abstractChartReadUnit A i q (G.flow (-Real.pi) (abstractChartUnitState A j p w)) (hg w)
  have hgEq : ∀ w,abstractChartUnitState A i q (g w)=G.flow (-Real.pi) (abstractChartUnitState A j p w) :=
    fun w=>abstractChartReadUnitReconstruct A i q _ (hg w)
  have hfg : ∀ u,g (f u)=u := by
    intro u
    apply abstractChartUnitStateInjective A i q
    rw [hgEq,hfEq,←G.groupLaw (-Real.pi) Real.pi,neg_add_cancel,G.initial]
  have hgf : ∀ w,f (g w)=w := by
    intro w
    apply abstractChartUnitStateInjective A j p
    rw [hfEq,hgEq,←G.groupLaw Real.pi (-Real.pi),add_neg_cancel,G.initial]
  have hflow : ∀ t,Continuous (G.flow t) := fun t=>continuous_iff_continuousAt.mpr
    (fun z=>(abstractActualFlowGlobalC1 A G t z).1)
  have hfc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro u
    apply tendsto_subtype_rng.mpr
    have hv := (abstractStatePhaseCoordinatesContinuousAt A j
      (G.flow Real.pi (abstractChartUnitState A i q u))
      (by rw [hf u];exact (A.chart j).map_target p.property)).snd
    exact hv.comp (f:=G.flow Real.pi ∘ abstractChartUnitState A i q) ((hflow Real.pi).comp (abstractChartUnitStateContinuous A i q)).continuousAt
  have hgc : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro w
    apply tendsto_subtype_rng.mpr
    have hv := (abstractStatePhaseCoordinatesContinuousAt A i
      (G.flow (-Real.pi) (abstractChartUnitState A j p w))
      (by rw [hg w];exact (A.chart i).map_target q.property)).snd
    exact hv.comp (f:=G.flow (-Real.pi) ∘ abstractChartUnitState A j p) ((hflow (-Real.pi)).comp (abstractChartUnitStateContinuous A j p)).continuousAt
  let H : AbstractGaugeUnit (abstractAtlasGauge A i q) ≃ₜ AbstractGaugeUnit (abstractAtlasGauge A j p) :=
    ⟨⟨f,g,hfg,hgf⟩,hfc,hgc⟩
  exact ⟨j,p,H,hfEq,hgEq⟩

end
end HomogeneousRanders
