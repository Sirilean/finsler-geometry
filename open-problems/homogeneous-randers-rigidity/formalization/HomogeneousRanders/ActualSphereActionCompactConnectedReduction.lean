import HomogeneousRanders.ActualSphereActionConnectedReduction
import HomogeneousRanders.ActualSphereActionFiniteJetTopology
import Mathlib.Topology.Separation.Regular

/-! Compact connected-component transitivity without any
local-connectedness or Lie-group hypothesis on the acting group.
A nonintersecting orbit fibre is compact and is separated from
the identity component by a clopen neighborhood. The orbit
map is both open and closed, so its image would disconnect the
homogeneous sphere. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Topology

theorem actualCompactOpenMap_connectedComponent_surjective {G X:Type*}
    [TopologicalSpace G] [T2Space G] [CompactSpace G]
    [TopologicalSpace X] [T2Space X] [PreconnectedSpace X]
    (q:G→X) (hq:Continuous q) (ho:IsOpenMap q) (a:G) (y:X):
    ∃ b:G,b∈connectedComponent a ∧ q b=y:=by
  by_contra hn
  let K:Set G:=q ⁻¹' {y}
  have hK:IsCompact K:=(isClosed_singleton.preimage hq).isCompact
  let I:Type _ := {V:Set G // IsClopen V ∧ a∈V}
  let U:I→Set G:=fun V=>V.valᶜ
  have hU:∀ i,IsOpen (U i):=fun i=>i.property.1.1.isOpen_compl
  have hsub:K⊆⋃ i,U i:=by
    intro b hb
    have hbc:b∉connectedComponent a:=fun h=>hn ⟨b,h,hb⟩
    rw [connectedComponent_eq_iInter_isClopen a,Set.mem_iInter] at hbc
    push_neg at hbc
    obtain ⟨i,hi⟩:=hbc
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  letI:Nonempty I:=⟨⟨univ,isClopen_univ,mem_univ _⟩⟩
  have hd:Directed (·⊆·) U:=by
    intro i j
    let k:I:=⟨i.val∩j.val,i.property.1.inter j.property.1,⟨i.property.2,j.property.2⟩⟩
    exact ⟨k,fun z hz h=>hz h.1,fun z hz h=>hz h.2⟩
  obtain ⟨i,hi⟩:=hK.elim_directed_cover U hU hsub hd
  let O:Set X:=q '' i.val
  have hc:IsClosed O:=(i.property.1.1.isCompact.image hq).isClosed
  have hO:IsOpen O:=ho _ i.property.1.2
  have hne:O.Nonempty:=⟨q a,⟨a,i.property.2,rfl⟩⟩
  have hy:y∉O:=by
    rintro ⟨b,hb,hby⟩
    have hK':b∈K:=hby
    exact hi hK' hb
  rw [IsClopen.eq_univ ⟨hc,hO⟩ hne] at hy
  exact hy (mem_univ _)

theorem actualCompactIdentityComponentTransitive {G X:Type*}
    [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G] [CompactSpace G]
    [TopologicalSpace X] [T2Space X] [PreconnectedSpace X] [MulAction G X] [ContinuousSMul G X]
    (hTrans:∀ x y:X,∃ g:G,g • x=y) (x y:X):
    ∃ g:Subgroup.connectedComponentOfOne G,(g:G) • x=y:=by
  obtain ⟨g,hg,hy⟩:=actualCompactOpenMap_connectedComponent_surjective
    (fun g:G=>g • x) (continuous_id.smul continuous_const)
    (actualCompactOrbitMapOpen x hTrans) 1 y
  exact ⟨⟨g,hg⟩,hy⟩

end
end HomogeneousRanders
