import HomogeneousRanders.ActualSphereActionUnitQuaternionSubgroupClassification
import HomogeneousRanders.ActualSphereActionProductDirectionDimension

/-! For two actual unit-quaternion factors acting freely and
jointly transitively on a sphere of dimension >2, a stabilizer
projection is either trivial or the entire quaternion factor.
In the latter case the other factor acts transitively. In the
former the whole product itself is homeomorphic to the sphere.
The last topological impossibility is kept separate. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology

theorem actualSimplyConnected_product {X Y:Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace X] [SimplyConnectedSpace Y]:
    SimplyConnectedSpace (X×Y):=by
  apply simply_connected_iff_paths_homotopic'.mpr
  refine ⟨⟨inferInstance, fun x y => ⟨(PathConnectedSpace.somePath x.1 y.1).prod (PathConnectedSpace.somePath x.2 y.2)⟩⟩,?_⟩
  intro a b p q
  obtain ⟨H⟩:=SimplyConnectedSpace.paths_homotopic (p.map continuous_fst) (q.map continuous_fst)
  obtain ⟨K⟩:=SimplyConnectedSpace.paths_homotopic (p.map continuous_snd) (q.map continuous_snd)
  refine ⟨{toFun:=fun z=>(H z,K z),continuous_toFun:=H.continuous.prodMk K.continuous, map_zero_left:=?_,map_one_left:=?_,prop':=?_}⟩
  · intro t
    exact Prod.ext (H.map_zero_left t) (K.map_zero_left t)
  · intro t
    exact Prod.ext (H.map_one_left t) (K.map_one_left t)
  · intro s t ht
    exact Prod.ext (H.prop' s t ht) (K.prop' s t ht)

abbrev ActualTwoQuat:=ActualUnitQuaternion×ActualUnitQuaternion

instance actualTwoQuatSimplyConnected:SimplyConnectedSpace ActualTwoQuat:=
  actualSimplyConnected_product

instance actualUnitQuaternionT2:T2Space ActualUnitQuaternion:=
  actualUnitQuaternionSphereHomeo.isEmbedding.t2Space

variable {n:ℕ} [MulAction ActualTwoQuat (RoundSphereType n)]

def actualTwoQuatStabilizerFst (x:RoundSphereType n):
    MulAction.stabilizer ActualTwoQuat x→*ActualUnitQuaternion:=
  (MonoidHom.fst ActualUnitQuaternion ActualUnitQuaternion).comp (MulAction.stabilizer ActualTwoQuat x).subtype

theorem actualTwoQuatStabilizerFst_injective (x:RoundSphereType n)
    (hFree:∀ q:ActualUnitQuaternion,((1,q):ActualTwoQuat) • x=x→q=1):
    Function.Injective (actualTwoQuatStabilizerFst x):=by
  intro s t h
  have hst:s.val.1=t.val.1:=h
  have hu:(t.val⁻¹*s.val) • x=x:=by
    rw [mul_smul]
    rw [show (s.val • x)=x from s.property]
    exact (MulAction.stabilizer ActualTwoQuat x).inv_mem t.property
  have he:(t.val⁻¹*s.val)=((1,t.val.2⁻¹*s.val.2):ActualTwoQuat):=by
    apply Prod.ext
    · change t.val.1⁻¹*s.val.1=1
      rw [hst,inv_mul_cancel]
    · rfl
  rw [he] at hu
  have h2:t.val.2⁻¹*s.val.2=1:=hFree _ hu
  exact Subtype.ext (Prod.ext hst (inv_mul_eq_one.mp h2).symm)

theorem actualTwoQuat_jointTransitivity_dichotomy (hn:2<n)
    (x:RoundSphereType n) [CompactSpace (MulAction.stabilizer ActualTwoQuat x)]
    (E:(ActualTwoQuat⧸MulAction.stabilizer ActualTwoQuat x)≃ₜRoundSphereType n)
    (hFree:∀ q:ActualUnitQuaternion,((1,q):ActualTwoQuat) • x=x→q=1)
    (hOrbit:∀ y:RoundSphereType n,∃ g:ActualTwoQuat,g • x=y)
    (hc:Continuous (fun g:ActualTwoQuat=>g • x)):
    (∀ y:RoundSphereType n,∃ q:ActualUnitQuaternion,((1,q):ActualTwoQuat) • x=y) ∨
      Nonempty (ActualTwoQuat≃ₜRoundSphereType n):=by
  let S:=MulAction.stabilizer ActualTwoQuat x
  let D:=actualMatrixEmbedding_product actualUnitQuaternionEmbedding actualUnitQuaternionEmbedding
  letI:T2Space (ActualTwoQuat⧸S):=E.isEmbedding.t2Space
  letI:SimplyConnectedSpace S:=actualSphereStabilizer_simplyConnected hn D S E
  let f:=actualTwoQuatStabilizerFst x
  have hf:Function.Injective f:=actualTwoQuatStabilizerFst_injective x hFree
  have hfc:Continuous f:=continuous_fst.comp continuous_subtype_val
  let e:=actualMonoidHom_rangeEquiv f hf
  have hec:Continuous e:=hfc.subtype_mk _
  have hCompact:IsCompact (f.range:Set ActualUnitQuaternion):=by
    have hEq:(f.range:Set ActualUnitQuaternion)=Set.range f:=rfl
    rw [hEq];exact isCompact_range hfc
  letI:CompactSpace f.range:=isCompact_iff_compactSpace.mp hCompact
  let H:S≃ₜf.range:=(show Continuous e.toEquiv from hec).homeoOfEquivCompactToT2
  letI:SimplyConnectedSpace f.range:=actualHomeomorph_simplyConnected H.symm
  rcases actualUnitQuaternion_compactSimplyConnectedSubgroup_classify f.range with h0|h1
  · right
    have hS:S=⊥:=by
      apply le_antisymm _ bot_le
      intro g hg
      let s:S:=⟨g,hg⟩
      have hs:f s=1:=by
        apply Subgroup.mem_bot.mp
        rw [←h0]
        exact ⟨s,rfl⟩
      have he:s=1:=hf (by simpa using hs)
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val he)
    have hi:Function.Injective (fun g:ActualTwoQuat=>g • x):=by
      intro g h he
      change g • x = h • x at he
      have hfix:(h⁻¹*g) • x=x:=by
        rw [mul_smul,he,←mul_smul,inv_mul_cancel,one_smul]
      have hm:h⁻¹*g∈S:=hfix
      rw [hS] at hm
      exact (inv_mul_eq_one.mp (Subgroup.mem_bot.mp hm)).symm
    let equiv:=Equiv.ofBijective (fun g:ActualTwoQuat=>g • x) ⟨hi,fun y=>hOrbit y⟩
    exact ⟨(show Continuous equiv from hc).homeoOfEquivCompactToT2⟩
  · left
    intro y
    obtain ⟨g,rfl⟩:=hOrbit y
    have hg:g.1∈f.range:=by rw [h1];exact Subgroup.mem_top _
    obtain ⟨s,hs⟩:=hg
    have hs1:s.val.1=g.1:=hs
    let q:=g.2*s.val.2⁻¹
    refine ⟨q,?_⟩
    have hEq:((1,q):ActualTwoQuat)=g*s.val⁻¹:=by
      apply Prod.ext
      · change 1=g.1*s.val.1⁻¹
        rw [hs1,mul_inv_cancel]
      · rfl
    rw [hEq,mul_smul,show s.val⁻¹ • x=x from S.inv_mem s.property]

end
end HomogeneousRanders
