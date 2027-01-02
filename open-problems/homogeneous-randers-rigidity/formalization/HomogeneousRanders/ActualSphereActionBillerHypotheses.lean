import HomogeneousRanders.ActualSphereActionActualLieRecognition
import HomogeneousRanders.SphereSimplyConnectedTopological

/-! Exact connected effective compact Lie homogeneous sphere
input to the standard-action classification. The quotient is
identified with the actual sphere by the orbit map, not by
an assumed standard linear action. The classification itself
is a separate theorem; this file proves its group-action
premises for the actual isometry group. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Topology

section
variable {G X:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

abbrev actualConnectedGroup (G:Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]:=
  Subgroup.connectedComponentOfOne G

theorem actualConnectedGroup_connected:
    ConnectedSpace (actualConnectedGroup G):=by
  exact Subtype.connectedSpace (isConnected_connectedComponent (x := (1:G)))

theorem actualConnectedGroup_compact [CompactSpace G]:
    CompactSpace (actualConnectedGroup G):=by
  exact isCompact_iff_compactSpace.mp (show IsCompact (actualConnectedGroup G : Set G) from isClosed_connectedComponent.isCompact)

theorem actualConnectedGroup_action_continuous:
    ContinuousSMul (actualConnectedGroup G) X:=by
  constructor
  exact (continuous_subtype_val.comp continuous_fst).smul continuous_snd

end

theorem actualConnectedGroup_action_faithful {G X:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [FaithfulSMul G X]:
    FaithfulSMul (actualConnectedGroup G) X:=by
  constructor
  intro a b h
  apply Subtype.ext
  exact eq_of_smul_eq_smul h

structure ActualBillerSphereInput (G:Type*) [Group G] [TopologicalSpace G]
    (n:ℕ) [MulAction G (RoundSphereType n)] where
  [compact:CompactSpace G]
  [connected:ConnectedSpace G]
  [hausdorff:T2Space G]
  [continuousAction:ContinuousSMul G (RoundSphereType n)]
  [faithful:FaithfulSMul G (RoundSphereType n)]
  lie:ActualLieRecognition G
  x:RoundSphereType n
  stabilizerClosed:IsClosed ((MulAction.stabilizer G x):Set G)
  transitive:∀ y z:RoundSphereType n,∃ g:G,g • y=z
  quotientSphere:(G ⧸ MulAction.stabilizer G x)≃ₜRoundSphereType n
  orbitEquiv:∀ g:G,quotientSphere (g:G ⧸ MulAction.stabilizer G x)=g • x

theorem actualIsometryGroup_billerSphereInput {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F)
    (hHom:Homogeneous F) (x:RoundSphereType n):
    letI:=actualIsometryGroupTopology F
    letI:=actualIsometryGroup_topological hn P hShort
    letI:=actualIsometryGroupMulAction F
    Nonempty (ActualBillerSphereInput (actualConnectedGroup (ActualFinslerIsometryGroup F)) n):=by
  letI:=actualIsometryGroupTopology F
  letI:=actualIsometryGroup_topological hn P hShort
  letI:=actualIsometryGroup_compact hn P hShort
  letI:=actualIsometryGroup_T2 F
  letI:=actualIsometryGroupMulAction F
  letI:=actualIsometryGroup_continuousSMul hn P hShort
  letI:=actualIsometryGroup_faithfulSMul F
  let H:=actualConnectedGroup (ActualFinslerIsometryGroup F)
  letI:ConnectedSpace H:=actualConnectedGroup_connected
  letI:CompactSpace H:=actualConnectedGroup_compact
  letI:ContinuousSMul H (RoundSphereType n):=actualConnectedGroup_action_continuous
  letI:FaithfulSMul H (RoundSphereType n):=actualConnectedGroup_action_faithful
  obtain ⟨L⟩:=actualIsometryGroup_connectedLieRecognition hn P hShort x
  have ht:∀ y z:RoundSphereType n,∃ g:H,g • y=z:=by
    intro y z
    exact actualIsometryGroup_connectedComponent_transitive hn P hShort hHom y z
  exact ⟨{lie:=L,x:=x,stabilizerClosed:=actualActionStabilizer_closed x, transitive:=ht,quotientSphere:=actualCompactHomogeneousSpaceHomeomorph x ht, orbitEquiv:=actualCompactHomogeneousSpaceHomeomorph_mk x ht}⟩

theorem actualBillerInput_stabilizer_coreFree {G:Type*} [Group G] [TopologicalSpace G] {n:ℕ}
    [MulAction G (RoundSphereType n)] (B:ActualBillerSphereInput G n)
    (N:Subgroup G) [N.Normal] (h:N≤MulAction.stabilizer G B.x):N=⊥:=by
  letI:=B.faithful
  exact actualActionStabilizer_coreFree B.transitive B.x N h

end
end HomogeneousRanders
