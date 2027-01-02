import HomogeneousRanders.AbstractActualJetClosureClosed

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
  (hn : 2≤n) (hK : AbstractAtlasConstantFlag A 1)

def abstractActualIsometryTopology : TopologicalSpace (AbstractActualIsometryGroup A) :=
  TopologicalSpace.induced (abstractActualIsometryUnitField A) inferInstance

local instance : TopologicalSpace (AbstractActualIsometryGroup A) := abstractActualIsometryTopology A

set_option linter.unusedSectionVars false in
theorem abstractActualIsometryFieldContinuous :
    Continuous (abstractActualIsometryUnitField A) := continuous_induced_dom

include G hn hK in
theorem abstractActualIsometryCompact :
    CompactSpace (AbstractActualIsometryGroup A) := by
  letI := abstractTangentHausdorff A
  let F := abstractActualIsometryUnitField A
  let e := Equiv.ofInjective F (abstractActualUnitFieldInjective A hn)
  have hInd : IsInducing e := by
    apply IsInducing.subtypeVal.of_comp_iff.mp
    change IsInducing F
    exact ⟨rfl⟩
  have hc : Continuous e.symm := hInd.continuous_iff.mpr (by
    have he : e∘e.symm=id := funext e.apply_symm_apply
    rw [he];exact continuous_id)
  letI : CompactSpace (range F) := isCompact_iff_compactSpace.mp (abstractActualUnitJetRangeCompact A G hn hK)
  exact ⟨by
    rw [←e.symm.surjective.range_eq]
    exact isCompact_range hc⟩

include hn in
theorem abstractActualIsometryHausdorff :
    T2Space (AbstractActualIsometryGroup A) := by
  letI := abstractTangentHausdorff A
  exact (show IsEmbedding (abstractActualIsometryUnitField A) from
    ⟨⟨rfl⟩,abstractActualUnitFieldInjective A hn⟩).t2Space

include hn in
theorem abstractActualIsometryBaseEvaluationContinuous (x : M) :
    Continuous (fun D : AbstractActualIsometryGroup A=>D.val x) := by
  obtain ⟨u,hu⟩ := abstractActualUnitBaseSurjective A (by omega : 1≤n) x
  have he : (fun D : AbstractActualIsometryGroup A=>D.val x)=
      (fun D=>abstractUnitStateBase A (abstractActualIsometryUnitField A D u)) := by
    funext D
    unfold abstractActualIsometryUnitField
    rw [abstractAtlasUnitLiftBase,abstractActualIsometryRepresentativeBase,hu]
  rw [he]
  exact (abstractUnitStateBaseContinuous A).comp ((continuous_apply u).comp (abstractActualIsometryFieldContinuous A))

include G hn hK in
theorem abstractActualIsometryPointwiseEmbedding :
    IsEmbedding (fun D : AbstractActualIsometryGroup A=>(D.val:M→M)) := by
  letI := abstractActualIsometryCompact A G hn hK
  letI := abstractActualIsometryHausdorff A hn
  have hc : Continuous (fun D : AbstractActualIsometryGroup A=>(D.val:M→M)) :=
    continuous_pi (abstractActualIsometryBaseEvaluationContinuous A hn)
  exact (hc.isClosedEmbedding (fun D E h=>Subtype.ext (by ext x;exact congrFun h x))).isEmbedding

end
end HomogeneousRanders
