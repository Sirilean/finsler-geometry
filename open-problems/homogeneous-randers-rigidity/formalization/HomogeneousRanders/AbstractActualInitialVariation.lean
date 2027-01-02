import HomogeneousRanders.AbstractActualFlowGlobalC1
import HomogeneousRanders.AbstractLocalC1FlowUniformVariation

/-! For an actual differentiable initial family of unit states,
differentiate the actual global flow in its initial parameter.
A local two-sided Picard family gives the actual time ODE of this
derivative in every chart, not merely a formal variation field. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))

def AbstractSmoothInitialFamily (c : ℝ→AbstractManifoldUnitState A) : Prop :=
  ContinuousAt c 0 ∧ ∀ i,abstractUnitStateBase A (c 0)∈(A.chart i).source →
    ContDiffAt ℝ 1 (abstractStatePhaseCoordinates A i ∘ c) 0

def abstractActualInitialVariationPhase (c : ℝ→AbstractManifoldUnitState A)
    (i : I) (t : ℝ) : AbstractChartPhase n :=
  deriv (fun s=>abstractStatePhaseCoordinates A i (G.flow t (c s))) 0

theorem abstractActualInitialFamilyAtTime
    (c : ℝ→AbstractManifoldUnitState A) (hc : AbstractSmoothInitialFamily A c) (t : ℝ) :
    AbstractSmoothInitialFamily A (fun s=>G.flow t (c s)) := by
  have h := abstractActualFlowGlobalC1 A G t (c 0)
  refine ⟨h.1.comp hc.1,?_⟩
  intro j hj
  obtain ⟨i,hi⟩ := A.cover (abstractUnitStateBase A (c 0))
  obtain ⟨F,hF,hEq⟩ := h.2 i j hi hj
  have hFC := hF.comp 0 (hc.2 i hi)
  apply hFC.congr_of_eventuallyEq
  exact hc.1.eventually hEq

theorem abstractActualInitialVariationHasDerivAt
    (c : ℝ→AbstractManifoldUnitState A) (hc : AbstractSmoothInitialFamily A c)
    (i : I) (t : ℝ) (hi : abstractUnitStateBase A (G.flow t (c 0))∈(A.chart i).source) :
    HasDerivAt (fun s=>abstractStatePhaseCoordinates A i (G.flow t (c s)))
      (abstractActualInitialVariationPhase A G c i t) 0 :=
  ((abstractActualInitialFamilyAtTime A G c hc t).2 i hi).differentiableAt_one.hasDerivAt

theorem abstractActualInitialVariationLinearODE
    (c : ℝ→AbstractManifoldUnitState A) (hc : AbstractSmoothInitialFamily A c)
    (i : I) (t : ℝ) (hi : abstractUnitStateBase A (G.flow t (c 0))∈(A.chart i).source) :
    HasDerivAt (abstractActualInitialVariationPhase A G c i)
      (fderiv ℝ (abstractChartPhaseField A i) (abstractStatePhaseCoordinates A i (G.flow t (c 0)))
        (abstractActualInitialVariationPhase A G c i t)) t := by
  let d := fun s=>G.flow t (c s)
  let p := abstractStatePhaseCoordinates A i (d 0)
  let a := abstractActualInitialVariationPhase A G c i t
  let f := abstractChartPhaseField A i
  let Z := abstractActualInitialVariationPhase A G c i
  have hd := abstractActualInitialFamilyAtTime A G c hc t
  have hp : p∈abstractChartSlit A i := abstractUnitStateSlit A i (d 0) hi
  obtain ⟨r,hr,ε,hε,F,h0,hODE,hS,hVar⟩ := abstractLocalC1ODEFlowInsideOpenUniformVariation
    f p ((abstractChartPhaseFieldSmooth A i p hp).of_le (by simp))
    (abstractChartSlit A i) (abstractChartSlitOpen A i) hp
  obtain ⟨J,hJ0,hJD,hJF⟩ := hVar p (Metric.mem_ball_self hr)
  have hn : ∀ᶠ s : ℝ in nhds 0,abstractUnitStateBase A (d s)∈(A.chart i).source ∧
      abstractStatePhaseCoordinates A i (d s)∈Metric.ball p r := by
    filter_upwards [((abstractUnitStateBaseContinuous A).continuousAt.comp hd.1).eventually
        ((A.chart i).open_source.mem_nhds hi),
      (hd.2 i hi).continuousAt.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))] with s hs hb
    exact ⟨hs,hb⟩
  have hEq : ∀ u∈Ioo (-ε) ε, (fun s=>abstractStatePhaseCoordinates A i (G.flow (u+t) (c s)))=ᶠ[nhds 0]
      (fun s=>F (abstractStatePhaseCoordinates A i (d s)) u) := by
    intro u hu
    filter_upwards [hn] with s hs
    rw [G.groupLaw u t]
    exact (abstractActualFlowLocalODEIdentification A G i ε hε
      (F (abstractStatePhaseCoordinates A i (d s))) (hODE _ hs.2) (hS _ hs.2)
      (d s) hs.1 (h0 _ hs.2) u hu).2
  have hZ : ∀ u∈Ioo (-ε) ε,Z (u+t)=J u a := by
    intro u hu
    have hD := (hJF u hu).comp_hasDerivAt 0 (abstractActualInitialVariationHasDerivAt A G c hc i t hi)
    exact (hD.congr_of_eventuallyEq (hEq u hu)).deriv
  have hD := (hJD 0 (by constructor <;> linarith)).clm_apply (hasDerivAt_const 0 a)
  have ha : J 0 a=a := by rw [hJ0];rfl
  have hF0 : F p 0=p := h0 p (Metric.mem_ball_self hr)
  have hD' : HasDerivAt (fun s=>J s a) (fderiv ℝ f p a) 0 := by
    simpa [hF0,ha,ContinuousLinearMap.comp_apply] using hD
  have htr : HasDerivAt (fun s : ℝ=>s-t) 1 t := (hasDerivAt_id t).sub_const t
  have hnear : Z=ᶠ[nhds t](fun s=>J (s-t) a) := by
    filter_upwards [htr.continuousAt.eventually (Ioo_mem_nhds
      (show -ε<t-t by linarith) (show t-t<ε by linarith))] with s hs
    have h := hZ (s-t) hs
    rwa [sub_add_cancel] at h
  have h := (hD'.scomp_of_eq t htr (by simp)).congr_of_eventuallyEq hnear
  simpa [Z,a,p,f,d] using h

end
end HomogeneousRanders
