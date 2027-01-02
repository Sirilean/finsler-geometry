import HomogeneousRanders.ActualSphereActionCompactConnectedReduction

/-! Instantiate the preceding compact-group results on the
actual Finsler isometry permutations. The connected component
already acts continuously, faithfully and transitively,
independently of the classical Lieification theorem. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Topology

def actualIsometryGroupMulAction {n:ℕ} (F:SphereMetric (Fin (n+1))):
    MulAction (ActualFinslerIsometryGroup F) (RoundSphereType n) where
  smul:=fun A x=>A.val x
  one_smul:=fun _=>rfl
  mul_smul:=fun _ _ _=>rfl

theorem actualIsometryGroup_faithfulSMul {n:ℕ} (F:SphereMetric (Fin (n+1))):
    letI:=actualIsometryGroupMulAction F
    FaithfulSMul (ActualFinslerIsometryGroup F) (RoundSphereType n):=by
  letI:=actualIsometryGroupMulAction F
  exact ⟨fun h=>actualFinslerIsometryGroup_effective F _ _ h⟩

theorem actualIsometryGroup_continuousSMul {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F):
    letI:=actualIsometryGroupTopology F
    letI:=actualIsometryGroupMulAction F
    ContinuousSMul (ActualFinslerIsometryGroup F) (RoundSphereType n):=by
  letI:=actualIsometryGroupTopology F
  letI:=actualIsometryGroupMulAction F
  exact ⟨actualIsometryGroup_action_continuous hn P hShort⟩

theorem actualIsometryGroup_stabilizer_closed {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F)
    (x:RoundSphereType n):
    letI:=actualIsometryGroupTopology F
    IsClosed ((actualSphereIsotropy F x):Set (ActualFinslerIsometryGroup F)):=by
  letI:=actualIsometryGroupTopology F
  letI:=actualIsometryGroupMulAction F
  letI:=actualIsometryGroup_continuousSMul hn P hShort
  exact actualActionStabilizer_closed x

def actualIsometryGroup_homogeneousSpace {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F)
    (hHom:Homogeneous F) (x:RoundSphereType n):
    letI:=actualIsometryGroupTopology F
    (ActualFinslerIsometryGroup F ⧸ actualSphereIsotropy F x)≃ₜRoundSphereType n:=by
  letI:=actualIsometryGroupTopology F
  letI:=actualIsometryGroupMulAction F
  letI:=actualIsometryGroup_compact hn P hShort
  letI:=actualIsometryGroup_continuousSMul hn P hShort
  exact actualCompactHomogeneousSpaceHomeomorph x (actualFinslerIsometryGroup_transitive F hHom)

theorem actualIsometryGroup_connectedComponent_transitive {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F)
    (hHom:Homogeneous F) (x y:RoundSphereType n):
    letI:=actualIsometryGroupTopology F
    letI:=actualIsometryGroup_topological hn P hShort
    ∃ A:Subgroup.connectedComponentOfOne (ActualFinslerIsometryGroup F),A.val.val x=y:=by
  letI:=actualIsometryGroupTopology F
  letI:=actualIsometryGroup_topological hn P hShort
  letI:=actualIsometryGroup_T2 F
  letI:=actualIsometryGroup_compact hn P hShort
  letI:=actualIsometryGroupMulAction F
  letI:=actualIsometryGroup_continuousSMul hn P hShort
  letI:=sphereCoordinatePathConnected n (by omega)
  exact actualCompactIdentityComponentTransitive (actualFinslerIsometryGroup_transitive F hHom) x y

theorem actualIsometryGroup_connectedComponent_faithful {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F):
    letI:=actualIsometryGroupTopology F
    letI:=actualIsometryGroup_topological hn P hShort
    ∀ A B:Subgroup.connectedComponentOfOne (ActualFinslerIsometryGroup F),
      (∀ x:RoundSphereType n,A.val.val x=B.val.val x)→A=B:=by
  letI:=actualIsometryGroupTopology F
  letI:=actualIsometryGroup_topological hn P hShort
  intro A B h
  exact Subtype.ext (actualFinslerIsometryGroup_effective F A.val B.val h)

end
end HomogeneousRanders
