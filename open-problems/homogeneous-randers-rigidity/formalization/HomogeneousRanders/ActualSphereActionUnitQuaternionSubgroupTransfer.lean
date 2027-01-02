import HomogeneousRanders.ActualSphereActionUnitQuaternionMatrixExp

/-! For connected closed subgroups of the actual unit quaternion
group, inclusion of imaginary Lie direction images implies genuine
group inclusion. This is the literal exponential generation theorem,
so zero and full direction cases immediately yield zero/full groups. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology

theorem actualUnitQuaternion_directions_same_matrix
    (S T:Subgroup ActualUnitQuaternion) [CompactSpace S] [CompactSpace T]
    (u:actualMatrixGroupDirections (actualUnitQuaternionRestrictedEmbedding S))
    (v:actualMatrixGroupDirections (actualUnitQuaternionRestrictedEmbedding T))
    (h:actualUnitQuaternionDirectionIm S u=actualUnitQuaternionDirectionIm T v):
    u.val=v.val:=by
  rw [actualUnitQuaternionDirection_left S u,actualUnitQuaternionDirection_left T v]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · rw [actualUnitQuaternionDirection_imag S u,actualUnitQuaternionDirection_imag T v]
  · exact congrFun h j

theorem actualUnitQuaternionSubgroup_direction_mono
    (S T:Subgroup ActualUnitQuaternion) [CompactSpace S] [CompactSpace T] [ConnectedSpace T]
    (h:(LinearMap.range (actualUnitQuaternionDirectionIm T))≤(LinearMap.range (actualUnitQuaternionDirectionIm S))):
    T≤S:=by
  let D:=actualUnitQuaternionRestrictedEmbedding T
  let E:=actualUnitQuaternionRestrictedEmbedding S
  let K:=S.comap T.subtype
  have hExp:Set.range (actualMatrixGroupExp D)⊆K:=by
    rintro _ ⟨v,rfl⟩
    obtain ⟨u,hu⟩:=h ⟨v,rfl⟩
    have hm:=actualUnitQuaternion_directions_same_matrix S T u v hu
    let a:=actualMatrixGroupExp E u
    let b:=actualMatrixGroupExp D v
    have he:actualQuaternionLeft (actualUnitQuaternionVec a.val)=
        actualQuaternionLeft (actualUnitQuaternionVec b.val):=by
      have ha:actualQuaternionLeft (actualUnitQuaternionVec a.val)=NormedSpace.exp ℝ u.val:=
        actualMatrixGroupExp_value E u
      have hb:actualQuaternionLeft (actualUnitQuaternionVec b.val)=NormedSpace.exp ℝ v.val:=
        actualMatrixGroupExp_value D v
      rw [ha,hb,hm]
    have hab:a.val=b.val:=actualUnitQuaternion_ext (by
      simpa only [actualUnitQuaternionVec,actualQuaternionVec_inverse] using
        congrArg actualVecQuaternion (actualQuaternionLeft_injective he))
    change b.val ∈ S
    rw [← hab]
    exact a.property
  have hcl:=(Subgroup.closure_le K).mpr hExp
  rw [actualMatrixGroupExp_generate D] at hcl
  intro t ht
  exact hcl (Subgroup.mem_top (⟨t,ht⟩:T))

theorem actualUnitQuaternionSubgroup_zeroDirections
    (S:Subgroup ActualUnitQuaternion) [CompactSpace S] [ConnectedSpace S]
    (h:(LinearMap.range (actualUnitQuaternionDirectionIm S))=⊥):S=⊥:=by
  let D:=actualUnitQuaternionRestrictedEmbedding S
  have hz:∀ v:actualMatrixGroupDirections D,v=0:=by
    intro v
    apply actualUnitQuaternionDirectionIm_injective S
    have hv:actualUnitQuaternionDirectionIm S v∈(LinearMap.range (actualUnitQuaternionDirectionIm S)):=⟨v,rfl⟩
    rw [h] at hv
    rw [map_zero]
    exact (Submodule.mem_bot (R := ℝ)).mp hv
  have he:Set.range (actualMatrixGroupExp D)⊆(⊥:Subgroup S):=by
    rintro _ ⟨v,rfl⟩
    have h0 : actualMatrixGroupExp D 0 = 1 := by
      apply D.injectiveφ
      apply Units.ext
      simp [actualMatrixGroupExp_value, NormedSpace.exp_zero]
    rw [hz v,h0]
    exact Subgroup.one_mem _
  have hc:=(Subgroup.closure_le (⊥:Subgroup S)).mpr he
  rw [actualMatrixGroupExp_generate D] at hc
  apply le_antisymm _ bot_le
  intro s hs
  have h1:(⟨s,hs⟩:S)∈(⊥:Subgroup S):=hc (Subgroup.mem_top _)
  exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subgroup.mem_bot.mp h1))

theorem actualUnitQuaternionSubgroup_fullDirections
    (S:Subgroup ActualUnitQuaternion) [CompactSpace S]
    (h:(LinearMap.range (actualUnitQuaternionDirectionIm S))=⊤):S=⊤:=by
  let T:Subgroup ActualUnitQuaternion:=⊤
  letI:CompactSpace T:=isCompact_iff_compactSpace.mp (by
    change IsCompact (univ:Set ActualUnitQuaternion);exact isCompact_univ)
  let e:=fun q:ActualUnitQuaternion=>(⟨q,Subgroup.mem_top q⟩:T)
  have he:Continuous e:=continuous_id.subtype_mk _
  have hes:Function.Surjective e:=fun q=>⟨q.val,Subtype.ext rfl⟩
  letI:ConnectedSpace T:=hes.connectedSpace he
  have hIncl:(LinearMap.range (actualUnitQuaternionDirectionIm T))≤(LinearMap.range (actualUnitQuaternionDirectionIm S)):=by
    rw [h];exact le_top
  exact top_unique (actualUnitQuaternionSubgroup_direction_mono S T hIncl)

end
end HomogeneousRanders
