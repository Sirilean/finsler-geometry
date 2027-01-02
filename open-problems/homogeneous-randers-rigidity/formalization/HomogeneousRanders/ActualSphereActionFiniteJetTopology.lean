import HomogeneousRanders.ActualSphereActionIsotropyCompact

/-! The pointwise-value topology is also the topology induced
by a single actual one-jet. In particular the compact effective
isometry group is second countable: its faithful coordinate
one-jet lies in a finite-dimensional Euclidean space. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff

def actualIsometryFieldHomeomorph {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F):
    @Homeomorph (ActualFinslerIsometryGroup F) (ActualSphereJetClosureType F)
      (actualIsometryGroupTopology F) inferInstance:=by
  letI:=actualIsometryGroupTopology F
  exact (actualIsometryGroupValueHomeomorph F).trans (actualJetValueHomeomorph hn P hShort).symm

theorem actualIsometryFieldHomeomorph_apply {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F)
    (A:ActualFinslerIsometryGroup F):
    (actualIsometryFieldHomeomorph hn P hShort A).val=actualIsometryJetField A:=by
  let H:=actualJetValueHomeomorph hn P hShort
  let E:=actualIsometryGroupValueHomeomorph F
  let J:ActualSphereJetClosureType F:=⟨actualIsometryJetField A,subset_closure ⟨A,rfl⟩⟩
  have hHJ:H J=E A:=by
    apply Subtype.ext
    funext x
    apply Subtype.ext
    exact actualIsometryJetField_value A x
  have he:H.symm (E A)=J:=H.injective ((H.apply_symm_apply (E A)).trans hHJ.symm)
  exact congrArg Subtype.val he

theorem actualIsometrySingleJet_continuous {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F)
    (x:RoundSphereType n):
    letI:=actualIsometryGroupTopology F
    Continuous (actualJetCoordinateMap (F:=F) x):=by
  letI:=actualIsometryGroupTopology F
  let H:=actualIsometryFieldHomeomorph hn P hShort
  have he:actualJetCoordinateMap (F:=F) x=(fun J:ActualSphereJetClosureType F=>J.val x) ∘ H:=by
    funext A
    change actualJetCoordinateMap x A=(H A).val x
    rw [actualIsometryFieldHomeomorph_apply hn P hShort]
    rfl
  rw [he]
  exact ((continuous_apply x).comp continuous_subtype_val).comp H.continuous

theorem actualIsometrySingleJet_embedding {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F)
    (x:RoundSphereType n):
    letI:=actualIsometryGroupTopology F
    IsEmbedding (actualJetCoordinateMap (F:=F) x):=by
  letI:=actualIsometryGroupTopology F
  letI:=actualIsometryGroup_T2 F
  letI:=actualIsometryGroup_compact hn P hShort
  exact ((actualIsometrySingleJet_continuous hn P hShort x).isClosedEmbedding
    (actualJetCoordinateMap_injective hn F hAtlas x)).toIsEmbedding

theorem actualIsometryGroup_secondCountable {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F)
    (x:RoundSphereType n):
    @SecondCountableTopology (ActualFinslerIsometryGroup F) (actualIsometryGroupTopology F):=by
  letI:=actualIsometryGroupTopology F
  exact (actualIsometrySingleJet_embedding hn P hShort x).secondCountableTopology

end
end HomogeneousRanders
