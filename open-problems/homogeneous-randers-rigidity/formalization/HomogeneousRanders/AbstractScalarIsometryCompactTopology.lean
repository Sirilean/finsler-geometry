import HomogeneousRanders.AbstractScalarJetClosureClosed

/-! The actual isometry group is compact Hausdorff in its
pointwise unit-field topology. Its pointwise base-value
coordinates give the same topology by compactness and
Hausdorffness, exactly as for the actual sphere jet group. -/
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

def abstractScalarIsometryTopology : TopologicalSpace (AbstractActualIsometryGroup A) :=
  TopologicalSpace.induced (abstractActualIsometryUnitField A) inferInstance

local instance abstractScalarIsometryCompactTopologyLocalTopology : TopologicalSpace (AbstractActualIsometryGroup A) := abstractScalarIsometryTopology A

set_option linter.unusedSectionVars false in
theorem abstractScalarIsometryFieldContinuous :
    Continuous (abstractActualIsometryUnitField A) := continuous_induced_dom

include G hn hK τTime hτPos hτAll in
theorem abstractScalarIsometryCompact :
    CompactSpace (AbstractActualIsometryGroup A) := by
  letI := abstractTangentHausdorff A
  let F := abstractActualIsometryUnitField A
  let e := Equiv.ofInjective F (abstractScalarUnitFieldInjective A hn)
  have hInd : IsInducing e := by
    apply IsInducing.subtypeVal.of_comp_iff.mp
    change IsInducing F
    exact ⟨rfl⟩
  have hc : Continuous e.symm := hInd.continuous_iff.mpr (by
    have he : e∘e.symm=id := funext e.apply_symm_apply
    rw [he];exact continuous_id)
  letI : CompactSpace (range F) := isCompact_iff_compactSpace.mp (abstractScalarUnitJetRangeCompact A G hn hK τTime hτPos hτAll)
  exact ⟨by
    rw [←e.symm.surjective.range_eq]
    exact isCompact_range hc⟩

include hn in
theorem abstractScalarIsometryHausdorff :
    T2Space (AbstractActualIsometryGroup A) := by
  letI := abstractTangentHausdorff A
  exact (show IsEmbedding (abstractActualIsometryUnitField A) from
    ⟨⟨rfl⟩,abstractScalarUnitFieldInjective A hn⟩).t2Space

include hn in
theorem abstractScalarIsometryBaseEvaluationContinuous (x : M) :
    Continuous (fun D : AbstractActualIsometryGroup A=>D.val x) := by
  obtain ⟨u,hu⟩ := abstractActualUnitBaseSurjective A (by omega : 1≤n) x
  have he : (fun D : AbstractActualIsometryGroup A=>D.val x)=
      (fun D=>abstractUnitStateBase A (abstractActualIsometryUnitField A D u)) := by
    funext D
    unfold abstractActualIsometryUnitField
    rw [abstractAtlasUnitLiftBase,abstractActualIsometryRepresentativeBase,hu]
  rw [he]
  exact (abstractUnitStateBaseContinuous A).comp ((continuous_apply u).comp (abstractScalarIsometryFieldContinuous A))

include G hn hK τTime hτPos hτAll in
theorem abstractScalarIsometryPointwiseEmbedding :
    IsEmbedding (fun D : AbstractActualIsometryGroup A=>(D.val:M→M)) := by
  letI := abstractScalarIsometryCompact A G hn hK τTime hτPos hτAll
  letI := abstractScalarIsometryHausdorff A hn
  have hc : Continuous (fun D : AbstractActualIsometryGroup A=>(D.val:M→M)) :=
    continuous_pi (abstractScalarIsometryBaseEvaluationContinuous A hn)
  exact (hc.isClosedEmbedding (fun D E h=>Subtype.ext (by ext x;exact congrFun h x))).isEmbedding

end
end HomogeneousRanders
