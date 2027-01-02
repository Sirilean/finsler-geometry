import HomogeneousRanders.AbstractScalarJetClosureIsometry

/-! The realized actual isometry has precisely the original
limit field on every genuine unit tangent. Consequently the
range of actual isometry actions is closed and compact in
the pointwise unit-jet topology. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [SimplyConnectedSpace M] [CompactSpace M]
  {I : Type v} (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
  (hn : 3≤n) (hK : AbstractAtlasScalarFlag A)
    (τTime : ℝ) (hτPos : 0<τTime)
    (hτAll : ∀ z : AbstractManifoldUnitState A,AbstractAtlasFirstConjugateAt A (fun r=>G.flow r z) τTime)

include G hn hK τTime hτPos hτAll in
theorem abstractScalarJetClosureRealized
    (J : AbstractActualUnitJetField A) (hJ : J∈abstractActualUnitJetClosure A) :
    ∃ D : AbstractActualIsometryGroup A,abstractActualIsometryUnitField A D=J := by
  obtain ⟨D,hD⟩ := abstractScalarJetPointIsometry A G hn hK τTime hτPos hτAll J hJ
  let K : AbstractActualIsometryGroup A := ⟨D.base,⟨D,rfl⟩⟩
  have hKrep : abstractActualIsometryRepresentative A K=D :=
    abstractAtlasIsometryBaseInjective A (abstractActualIsometryRepresentativeBase A K)
  refine ⟨K,?_⟩
  funext z
  obtain ⟨i,hi⟩ := A.cover (abstractUnitStateBase A z)
  obtain ⟨j,hj⟩ := A.cover (abstractUnitStateBase A (J z))
  let q : (A.chart i).target := ⟨A.chart i (abstractUnitStateBase A z),(A.chart i).map_source hi⟩
  have hq : (A.chart i).symm q.val=abstractUnitStateBase A z := (A.chart i).left_inv hi
  let u := abstractChartReadUnit A i q z hq.symm
  have hu : abstractChartUnitState A i q u=z := abstractChartReadUnitReconstruct A i q z hq.symm
  have hbase : abstractUnitStateBase A (J z)=D.base (abstractUnitStateBase A z) := by
    rw [hD,abstractActualJetPointEq A (by omega : 1≤n) J hJ]
  unfold abstractActualIsometryUnitField
  rw [hKrep]
  apply abstractUnitStateChartCoordinatesUnique A j
  · rw [abstractAtlasUnitLiftBase,←hbase];exact hj
  · exact hj
  · unfold abstractStatePosition
    rw [abstractAtlasUnitLiftBase,hbase]
  · have h := abstractAtlasTangentLiftCoordinate A D i j z.val hi (by
      change D.base (abstractUnitStateBase A z)∈(A.chart j).source
      rwa [←hbase])
    change abstractStateVelocity A j (abstractAtlasUnitLift A D z)=
      fderiv ℝ (abstractIsometryCoordinateMap A D.base i j) q.val (abstractStateVelocity A i z) at h
    rw [h]
    unfold abstractIsometryCoordinateMap
    rw [show (D.base:M→M)=abstractActualJetPoint A (by omega : 1≤n) J from funext hD]
    have hj' : abstractActualJetPoint A (by omega : 1≤n) J ((A.chart i).symm q.val)∈(A.chart j).source := by
      rw [hq,←hD,←hbase];exact hj
    rw [abstractScalarJetPointDerivative A G hn hK τTime hτPos hτAll J hJ i j q hj',←hu,
      abstractActualJetUnitCoordinate A (by omega : 1≤n) J hJ i j q hj',abstractChartUnitStateVelocity]

include G hn hK τTime hτPos hτAll in
theorem abstractScalarUnitJetRangeCompact :
    IsCompact (range (abstractActualIsometryUnitField A)) := by
  have he : abstractActualUnitJetClosure A=range (abstractActualIsometryUnitField A) := by
    apply subset_antisymm
    · intro J hJ
      obtain ⟨D,hD⟩ := abstractScalarJetClosureRealized A G hn hK τTime hτPos hτAll J hJ
      exact ⟨D,hD⟩
    · exact subset_closure
  rw [←he]
  exact abstractActualUnitJetClosureCompact A (by omega : 1≤n)

set_option linter.unusedSectionVars false in
include hn in
theorem abstractScalarUnitFieldInjective :
    Injective (abstractActualIsometryUnitField A) := by
  intro D E h
  apply Subtype.ext
  ext x
  obtain ⟨z,hz⟩ := abstractActualUnitBaseSurjective A (by omega : 1≤n) x
  have he := congrArg (abstractUnitStateBase A) (congrFun h z)
  unfold abstractActualIsometryUnitField at he
  rw [abstractAtlasUnitLiftBase,abstractAtlasUnitLiftBase,abstractActualIsometryRepresentativeBase,
    abstractActualIsometryRepresentativeBase,hz] at he
  exact he

end
end HomogeneousRanders
