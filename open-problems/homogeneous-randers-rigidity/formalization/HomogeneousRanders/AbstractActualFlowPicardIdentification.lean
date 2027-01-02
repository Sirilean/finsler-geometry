import HomogeneousRanders.AbstractLocalC1FlowInside

/-! Identification of actual complete atlas-flow coordinates with
the actual local Picard family, by canonical geodesic uniqueness.
Thus an ordinary initial-parameter derivative of the local
family is a genuine initial derivative of the geodesic flow. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))

theorem abstractActualFlowLocalODEIdentification
    (i : I) (ε : ℝ) (hε : 0<ε) (z : ℝ→AbstractChartPhase n)
    (hD : ∀ t∈Icc (-ε) ε,HasDerivAt z (abstractChartPhaseField A i (z t)) t)
    (hS : ∀ t∈Icc (-ε) ε,z t∈abstractChartSlit A i)
    (x : AbstractManifoldUnitState A)
    (hx : abstractUnitStateBase A x∈(A.chart i).source)
    (h0 : z 0=abstractStatePhaseCoordinates A i x) :
    ∀ t∈Ioo (-ε) ε,
      abstractUnitStateBase A (G.flow t x)∈(A.chart i).source ∧
      abstractStatePhaseCoordinates A i (G.flow t x)=z t := by
  have hunit : A.norm i (z 0).1 (z 0).2=1 := by
    rw [h0]
    exact abstractAtlasUnitCoordinateNorm A i x hx
  let c := abstractActualLocalChartCurve A i ε hε z hD hS hunit
  have hc := abstractActualLocalChartCurveGeo A i ε hε z hD hS hunit
  have he : AbstractAtlasGeo A ε (fun r=>G.flow r x) :=
    fun r _=>abstractAtlasCompleteFlowGlobalGeodesic A G x r
  have hc0 : c 0=x := by
    unfold c
    rw [abstractActualLocalChartCurveAt A i ε hε z hD hS hunit 0 (by constructor <;> linarith)]
    apply abstractUnitStateChartCoordinatesUnique A i _ x
    · exact (A.chart i).map_target (hS 0 (by constructor <;> linarith)).1
    · exact hx
    · have h := (abstractPhaseUnitStateCoordinates A i i (z 0)
        (hS 0 (by constructor <;> linarith)) hunit ((A.chart i).map_target (hS 0 (by constructor <;> linarith)).1)).1
      rw [h]
      change A.chart i ((A.chart i).symm (z 0).1)=abstractStatePosition A i x
      rw [(A.chart i).right_inv (hS 0 (by constructor <;> linarith)).1,h0]
      rfl
    · have h := (abstractPhaseUnitStateCoordinates A i i (z 0)
        (hS 0 (by constructor <;> linarith)) hunit ((A.chart i).map_target (hS 0 (by constructor <;> linarith)).1)).2
      rw [h,abstractChartTransitionSelfDerivative A i (z 0).1
        (hS 0 (by constructor <;> linarith)).1,h0]
      rfl
  have hEq := abstractAtlasGeoUnique A ε c (fun r=>G.flow r x) hε hc he
    (hc0.trans (G.initial x).symm)
  intro t ht
  have heq : abstractActualLocalChartCurve A i ε hε z hD hS hunit t = G.flow t x := hEq ht
  rw [←heq,abstractActualLocalChartCurveAt A i ε hε z hD hS hunit t (Ioo_subset_Icc_self ht)]
  have hq := (hS t (Ioo_subset_Icc_self ht)).1
  have hB := (A.chart i).map_target hq
  refine ⟨hB,Prod.ext ?_ ?_⟩
  · exact (A.chart i).right_inv hq
  · exact abstractTangentCoordinateVelocitySame A i (⟨(z t).1,hq⟩,(z t).2)

/-- An actual local C¹ family yields chart-coordinate equality on
the complete geodesic flow at every nearby unit initial point.
The ambient extension is the real Picard family at that time. -/
theorem abstractActualFlowLocalPicardFamily
    (i : I) (p : AbstractChartPhase n) (hp : p∈abstractChartSlit A i) :
    ∃ r>0,∃ ε>0,∃ F : AbstractChartPhase n→ℝ→AbstractChartPhase n,
      (∀ x∈Metric.ball p r,∀ t∈Icc (-ε) ε,HasDerivAt (F x) (abstractChartPhaseField A i (F x t)) t) ∧
      (∀ T∈Icc 0 ε,ContDiffOn ℝ 1 (fun y=>F y T) (Metric.ball p r)) ∧
      (∀ x : AbstractManifoldUnitState A,∀ _hx : abstractUnitStateBase A x∈(A.chart i).source,
        abstractStatePhaseCoordinates A i x∈Metric.ball p r →
        ∀ t∈Ioo (-ε) ε,
          abstractUnitStateBase A (G.flow t x)∈(A.chart i).source ∧
          abstractStatePhaseCoordinates A i (G.flow t x)=F (abstractStatePhaseCoordinates A i x) t) := by
  obtain ⟨r,hr,ε,hε,F,h0,hD,hS,hVar⟩ := abstractLocalC1ODEFlowInsideOpen
    (abstractChartPhaseField A i) p ((abstractChartPhaseFieldSmooth A i p hp).of_le (by simp))
    (abstractChartSlit A i) (abstractChartSlitOpen A i) hp
  refine ⟨r,hr,ε,hε,F,hD,?_,?_⟩
  · intro T hT
    obtain ⟨J,hJ0,hJd,hJF,hC⟩ := hVar T hT
    exact hC
  · intro x hx hball
    exact abstractActualFlowLocalODEIdentification A G i ε hε
      (F (abstractStatePhaseCoordinates A i x)) (hD _ hball) (hS _ hball) x hx (h0 _ hball)

end
end HomogeneousRanders
