import HomogeneousRanders.AbstractActualScalarIsometryInvariant
import HomogeneousRanders.AbstractActualScalarCommonEndpoint

/-! The actual common positive first conjugate time propagates from
one genuine unit state to every genuine unit state on the original
homogeneous abstract manifold, using actual isometries and their
proved scalar/conjugacy invariance. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))

theorem abstractActualUnitStateNormalizedCoordinate
    (z : AbstractManifoldUnitState A) (i : I)
    (hi : abstractUnitStateBase A z∈(A.chart i).source)
    (fallback : AbstractManifoldUnitState A) :
    abstractActualVariableNormalizedState A i fallback (abstractStatePhaseCoordinates A i z)=z := by
  let p := abstractStatePhaseCoordinates A i z
  let c := abstractActualVariableNormalizedState A i fallback
  have hp := abstractUnitStateSlit A i z hi
  have hreg := abstractActualVariableNormalizedStateCoordinate A i fallback p hp
  have hci : abstractUnitStateBase A (c p)∈(A.chart i).source := by rw [hreg.1];exact (A.chart i).map_target hp.1
  have hEq := hreg.2
  have hU := abstractAtlasUnitCoordinateNorm A i z hi
  change A.norm i p.1 p.2=1 at hU
  rw [hU,inv_one,one_smul] at hEq
  exact abstractUnitStateChartCoordinatesUnique A i (c p) z hci hi (congrArg Prod.fst hEq) (congrArg Prod.snd hEq)

theorem abstractActualScalarSameBaseCommonTime
    (hn : 3≤n) (hK : AbstractAtlasScalarFlag A)
    (z w : AbstractManifoldUnitState A) (hbase : abstractUnitStateBase A w=abstractUnitStateBase A z)
    (T : ℝ) (hT : AbstractAtlasFirstConjugateAt A (fun t=>G.flow t z) T) :
    AbstractAtlasFirstConjugateAt A (fun t=>G.flow t w) T := by
  obtain ⟨i,hi⟩ := A.cover (abstractUnitStateBase A z)
  have hiw : abstractUnitStateBase A w∈(A.chart i).source := by rwa [hbase]
  let q : (A.chart i).target := ⟨abstractStatePosition A i z,(abstractUnitStateSlit A i z hi).1⟩
  have hq : abstractStatePosition A i w=q.val := by
    change A.chart i (abstractUnitStateBase A w) = A.chart i (abstractUnitStateBase A z)
    exact congrArg (fun p : M => A.chart i p) hbase
  let v : AbstractGaugeUnit (abstractAtlasGauge A i q) :=
    ⟨abstractStateVelocity A i z,abstractAtlasUnitCoordinateNorm A i z hi⟩
  let u : AbstractGaugeUnit (abstractAtlasGauge A i q) :=
    ⟨abstractStateVelocity A i w,by change A.norm i q.val (abstractStateVelocity A i w)=1;rw [←hq];exact abstractAtlasUnitCoordinateNorm A i w hiw⟩
  have hz : abstractActualVariableNormalizedState A i z (q.val,v.val)=z :=
    abstractActualUnitStateNormalizedCoordinate A z i hi z
  have hw : abstractActualVariableNormalizedState A i z (q.val,u.val)=w := by
    rw [←hq]
    exact abstractActualUnitStateNormalizedCoordinate A w i hiw z
  have hT' : AbstractAtlasFirstConjugateAt A
      (fun r=>G.flow r (abstractActualVariableNormalizedState A i z (q.val,v.val))) T := by rwa [hz]
  have he := abstractActualCommonFirstTimeAtBase A G hn hK i q z v T hT' u
  rwa [hw] at he

theorem abstractActualHomogeneousScalarCommonTime
    (hn : 3≤n) (hK : AbstractAtlasScalarFlag A) (hH : AbstractAtlasHomogeneous A)
    (z : AbstractManifoldUnitState A) (T : ℝ)
    (hT : AbstractAtlasFirstConjugateAt A (fun t=>G.flow t z) T) :
    ∀ w : AbstractManifoldUnitState A,AbstractAtlasFirstConjugateAt A (fun t=>G.flow t w) T := by
  intro w
  obtain ⟨ψ,hψ⟩ := hH (abstractUnitStateBase A z) (abstractUnitStateBase A w)
  let u := abstractAtlasUnitLift A (abstractAtlasIsometryInverse A ψ) w
  have hu : abstractUnitStateBase A u=abstractUnitStateBase A z := by
    rw [show u=abstractAtlasUnitLift A (abstractAtlasIsometryInverse A ψ) w from rfl,abstractAtlasUnitLiftBase]
    change ψ.base.symm (abstractUnitStateBase A w)=abstractUnitStateBase A z
    rw [←hψ,ψ.base.symm_apply_apply]
  have he := abstractActualScalarSameBaseCommonTime A G hn hK z u hu T hT
  have hψu : abstractAtlasUnitLift A ψ u=w := abstractAtlasUnitLiftRightInverse A ψ w
  have hi := (abstractActualScalarIsometryFirstConjugateIff A G (by omega) hK ψ u T).mpr he
  rwa [hψu] at hi

end
end HomogeneousRanders
