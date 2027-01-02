import HomogeneousRanders.ActualSphereActionSpin7Isotropy

/-! Genuine topological reduction: a compact finite-index normal subgroup
of a continuous transitive action on a connected Hausdorff space
still acts transitively. In a compact Lie group this applies to the
identity component. No Lie-group presentation theorem is asserted. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Topology

theorem finite_index_compact_subgroup_transitive
    {G X:Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [T2Space X]
    [PreconnectedSpace X] [MulAction G X] [ContinuousSMul G X]
    (H:Subgroup G) [H.Normal] [CompactSpace H] (n:ℕ) (r:Fin n→G)
    (hCover:∀ g:G,∃ i:Fin n,∃ h:H,r i*(h:G)=g)
    (hTrans:∀ x y:X,∃ g:G,g • x=y) (x y:X):
    ∃ h:H,(h:G) • x=y:=by
  classical
  let O:Set X:=Set.range (fun h:H=>(h:G) • x)
  let C:Fin n→Set X:=fun i=>Set.range (fun h:H=>(r i*(h:G)) • x)
  have hOcl:IsClosed O:=isCompact_range (continuous_subtype_val.smul continuous_const) |>.isClosed
  have hCcl:∀ i,IsClosed (C i):=by
    intro i
    have hc:Continuous (fun h:H=>r i • ((h:G) • x)):=continuous_const.smul (continuous_subtype_val.smul continuous_const)
    have hE:(fun h:H=>(r i*(h:G)) • x)=(fun h:H=>r i • ((h:G) • x)):=by funext h;rw [mul_smul]
    unfold C;rw [hE];exact (isCompact_range hc).isClosed
  have hAll:⋃ i,C i=Set.univ:=by
    ext z;constructor
    · intro _;exact Set.mem_univ _
    · intro _;obtain ⟨g,hg⟩:=hTrans x z
      obtain ⟨i,h,hh⟩:=hCover g
      exact Set.mem_iUnion.mpr ⟨i,h,by change (r i*(h:G)) • x=z; rw [hh,hg]⟩
  have hDich:∀ i,C i⊆O∨Disjoint (C i) O:=by
    intro i
    by_cases h:∃ z,z∈C i ∧ z∈O
    · obtain ⟨z,⟨a,ha⟩,⟨b,hb⟩⟩:=h
      left
      rintro w ⟨c,hc⟩
      let d:H:=⟨r i * ((c:G)*(a:G)⁻¹)*(r i)⁻¹,
        Subgroup.Normal.conj_mem (inferInstance : H.Normal) _ (H.mul_mem c.property (H.inv_mem a.property)) _⟩
      refine ⟨d*b,?_⟩
      have hEq:(r i*(a:G)) • x=(b:G) • x:=ha.trans hb.symm
      change ((d:G)*(b:G)) • x=w
      rw [mul_smul,←hEq,←mul_smul]
      have he:(d:G)*(r i*(a:G))=r i*(c:G):=by
        change r i * ((c:G)*(a:G)⁻¹)*(r i)⁻¹*(r i*(a:G))=r i*(c:G)
        group
      rw [he]
      exact hc
    · right
      rw [Set.disjoint_left]
      exact fun z hz hzo=>h ⟨z,hz,hzo⟩
  let J:Finset (Fin n):=Finset.univ.filter (fun i=>Disjoint (C i) O)
  have hComp:Oᶜ=⋃ i∈J,C i:=by
    ext z
    constructor
    · intro hz
      have hzall:z∈⋃ i,C i:=by rw [hAll];exact Set.mem_univ _
      obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hzall
      rcases hDich i with hs|hd
      · exact (hz (hs hi)).elim
      · exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨by simp [J,hd],hi⟩⟩
    · intro hz
      obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hz
      obtain ⟨hJ,hzC⟩:=Set.mem_iUnion.mp hi
      have hd:Disjoint (C i) O:=(Finset.mem_filter.mp hJ).2
      exact fun hzO=>Set.disjoint_left.mp hd hzC hzO
  have hOop:IsOpen O:=by
    rw [←isClosed_compl_iff,hComp]
    exact isClosed_biUnion_finset fun i _=>hCcl i
  have hOn:O.Nonempty:=⟨x,1,by simp⟩
  have hOu:O=Set.univ:=IsClopen.eq_univ ⟨hOcl,hOop⟩ hOn
  have hy:y∈O:=by rw [hOu];exact Set.mem_univ _
  exact hy

end
end HomogeneousRanders
