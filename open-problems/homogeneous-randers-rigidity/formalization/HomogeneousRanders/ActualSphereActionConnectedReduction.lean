import HomogeneousRanders.ActualSphereActionEffectiveQuotient
import HomogeneousRanders.ActualSphereActionIdentityComponent
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
 

/-! The identity component of a compact locally connected
topological group acts transitively on a connected homogeneous
Hausdorff space. This proves the original identity-component
reduction without a Lie classification or a cohomology premise. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Topology

theorem actualCompactOrbitMapOpen {G X:Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] (x:X)
    (hTrans:∀ x y:X,∃ g:G,g • x=y):
    IsOpenMap (fun g:G=>g • x):=by
  let E:=actualCompactHomogeneousSpaceHomeomorph x hTrans
  let q:=fun g:G=>(g:G ⧸ MulAction.stabilizer G x)
  have hq:IsOpenMap q:=QuotientGroup.isOpenMap_coe
  have he:(fun g:G=>g • x)=E ∘ q:=by
    funext g
    exact (actualCompactHomogeneousSpaceHomeomorph_mk x hTrans g).symm
  rw [he]
  exact E.isOpenMap.comp hq

theorem actualIdentityComponentTransitive {G X:Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [LocallyConnectedSpace G]
    [TopologicalSpace X] [T2Space X] [PreconnectedSpace X]
    [MulAction G X] [ContinuousSMul G X]
    (hTrans:∀ x y:X,∃ g:G,g • x=y) (x y:X):
    ∃ g:G,g∈connectedComponent (1:G) ∧ g • x=y:=by
  let V:=connectedComponent (1:G)
  let O:=(fun g:G=>g • x) '' V
  have hOc:IsClosed O:=by
    have hV:IsCompact V:=isClosed_connectedComponent.isCompact
    exact (hV.image (continuous_id.smul continuous_const)).isClosed
  have hOo:IsOpen O:=actualCompactOrbitMapOpen x hTrans _ isOpen_connectedComponent
  have hOn:O.Nonempty:=⟨x,1,mem_connectedComponent,by simp⟩
  have hOu:O=univ:=IsClopen.eq_univ ⟨hOc,hOo⟩ hOn
  have hy:y∈O:=by rw [hOu];exact mem_univ _
  exact hy

theorem actualIdentityComponentSubgroupTransitive {G X:Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [LocallyConnectedSpace G]
    [TopologicalSpace X] [T2Space X] [PreconnectedSpace X]
    [MulAction G X] [ContinuousSMul G X]
    (hTrans:∀ x y:X,∃ g:G,g • x=y) (x y:X):
    ∃ g:Subgroup.connectedComponentOfOne G,(g:G) • x=y:=by
  obtain ⟨g,hg,he⟩:=actualIdentityComponentTransitive hTrans x y
  exact ⟨⟨g,hg⟩,he⟩

theorem actualIdentityComponentNormal {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]:
    (Subgroup.connectedComponentOfOne G).Normal:=by
  constructor
  intro n hn g
  change n∈connectedComponent (1:G) at hn
  change g*n*g⁻¹∈connectedComponent (1:G)
  let f:=fun x:G=>g*x*g⁻¹
  have hf:Continuous f:=by fun_prop
  have hc:IsConnected (f '' connectedComponent (1:G)):=
    isConnected_connectedComponent.image f hf.continuousOn
  have h1:(1:G)∈f '' connectedComponent (1:G):=⟨1,mem_connectedComponent,by simp [f]⟩
  exact hc.subset_connectedComponent h1 ⟨n,hn,rfl⟩

end
end HomogeneousRanders
