import HomogeneousRanders.AbstractScalarCurvatureRegistration
import HomogeneousRanders.AbstractLocalScalarFirstRoot

/-! Intrinsic scalar curvature on the actual abstract unit tangent
state, and joint smoothness in time and an actual normalized local
initial-coordinate family. This supplies the genuine local K for the
parametric scalar first-root theorem. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff BigOperators
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))

def abstractActualStateScalar (z : AbstractManifoldUnitState A) : ℝ :=
  let i := Classical.choose (A.cover (abstractUnitStateBase A z))
  abstractAtlasScalarTrace A i (abstractStatePosition A i z) (abstractStateVelocity A i z)

include G in
theorem abstractActualStateScalarRegistration
    (hn : 2≤n) (hK : AbstractAtlasScalarFlag A) (z : AbstractManifoldUnitState A) (i : I)
    (hi : abstractUnitStateBase A z∈(A.chart i).source) :
    abstractActualStateScalar A z=
      abstractAtlasScalarTrace A i (abstractStatePosition A i z) (abstractStateVelocity A i z) := by
  unfold abstractActualStateScalar
  exact abstractScalarTraceChartIndependent A G hn hK z _ i (Classical.choose_spec (A.cover _)) hi

theorem abstractActualScalarAlongCompleteFlow
    (hn : 2≤n) (hK : AbstractAtlasScalarFlag A) (z : AbstractManifoldUnitState A) :
    AbstractAtlasScalarAlong A (fun t=>G.flow t z) (fun t=>abstractActualStateScalar A (G.flow t z)) := by
  intro i t hi
  dsimp only
  intro w hw
  rw [abstractActualStateScalarRegistration A G hn hK (G.flow t z) i hi]
  exact abstractScalarTraceNormalOperator A hn hK (fun r=>G.flow r z)
    (abstractAtlasCompleteFlowGlobalGeodesic A G z) i t hi w hw

def abstractActualParametricScalar (i : I) (fallback : AbstractManifoldUnitState A)
    (p : ℝ×AbstractChartPhase n) : ℝ :=
  abstractActualStateScalar A (G.flow p.1 (abstractActualVariableNormalizedState A i fallback p.2))

theorem abstractActualParametricScalarSmooth
    (hn : 2≤n) (hK : AbstractAtlasScalarFlag A) (i : I)
    (fallback : AbstractManifoldUnitState A) (p : ℝ×AbstractChartPhase n)
    (hp : p.2∈abstractChartSlit A i) :
    ContDiffAt ℝ ∞ (abstractActualParametricScalar A G i fallback) p := by
  let c := abstractActualVariableNormalizedState A i fallback
  let z := c p.2
  let y := G.flow p.1 z
  have hi : abstractUnitStateBase A z∈(A.chart i).source := by
    rw [(abstractActualVariableNormalizedStateCoordinate A i fallback p.2 hp).1]
    exact (A.chart i).map_target hp.1
  obtain ⟨j,hj⟩ := A.cover (abstractUnitStateBase A y)
  obtain ⟨H,hH,hEq⟩ := abstractActualJointTimeChartSmooth A G p.1 z i j hi hj
  obtain ⟨hcC,hcS⟩ := abstractActualVariableNormalizedStateSmooth A i fallback p.2 hp
  have hmap : ContinuousAt (fun q : ℝ×AbstractChartPhase n=>(c q.2,q.1)) p :=
    (hcC.comp continuousAt_snd).prodMk continuousAt_fst
  have hnear := hmap.eventually hEq
  let B := fun q : ℝ×AbstractChartPhase n=>(abstractStatePhaseCoordinates A i (c q.2),q.1)
  have hB : ContDiffAt ℝ ∞ B p := (hcS.comp p contDiffAt_snd).prodMk contDiffAt_fst
  let L := fun z : AbstractChartPhase n=>abstractAtlasScalarTrace A j z.1 z.2
  have hpEq : H (B p)=abstractStatePhaseCoordinates A j y := (hEq.self_of_nhds.2).symm
  have hL : ContDiffAt ℝ ∞ L (H (B p)) := by
    rw [hpEq]
    exact abstractAtlasScalarTraceSmooth A j _ _ (abstractUnitStateSlit A j y hj).1
      (abstractUnitStateSlit A j y hj).2
  apply (hL.comp p (hH.comp p hB)).congr_of_eventuallyEq
  filter_upwards [hnear] with q hq
  symm
  change L (H (B q))=abstractActualStateScalar A (G.flow q.1 (c q.2))
  rw [←hq.2,abstractActualStateScalarRegistration A G hn hK _ j hq.1]
  rfl

theorem abstractActualScalarAlongFlowSmooth
    (hn : 2≤n) (hK : AbstractAtlasScalarFlag A) (z : AbstractManifoldUnitState A) :
    ContDiff ℝ ∞ (fun t=>abstractActualStateScalar A (G.flow t z)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  obtain ⟨i,hi⟩ := A.cover (abstractUnitStateBase A z)
  let p := abstractStatePhaseCoordinates A i z
  have hp := abstractUnitStateSlit A i z hi
  let c := abstractActualVariableNormalizedState A i z
  have hreg := abstractActualVariableNormalizedStateCoordinate A i z p hp
  have hc : c p=z := by
    have hci : abstractUnitStateBase A (c p)∈(A.chart i).source := by rw [hreg.1];exact (A.chart i).map_target hp.1
    have hEq := hreg.2
    have hU := abstractAtlasUnitCoordinateNorm A i z hi
    change A.norm i p.1 p.2=1 at hU
    rw [hU,inv_one,one_smul] at hEq
    exact abstractUnitStateChartCoordinatesUnique A i (c p) z hci hi (congrArg Prod.fst hEq) (congrArg Prod.snd hEq)
  have h := (abstractActualParametricScalarSmooth A G hn hK i z (t,p) hp).comp t
    (contDiffAt_id.prodMk contDiffAt_const)
  change ContDiffAt ℝ ∞ (fun s=>abstractActualStateScalar A (G.flow s (c p))) t at h
  simpa only [hc] using h

end
end HomogeneousRanders
