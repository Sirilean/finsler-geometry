import HomogeneousRanders.ActualSphereActionUnitQuaternionSubgroupTransfer

/-! The genuine circle subgroup in a fixed unit imaginary
quaternion plane. Products and inverses are coordinate
identities; a one-dimensional direction image forces a
connected closed subgroup into this plane. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology

def actualQuaternionAxisValue (u:Vec (Fin 3)) (a b:ℝ):Q4:=
  Q4.add (Q4.realQ a) (Q4.scale b (imag3 u))

theorem actualQuaternionAxisValue_norm (u:Vec (Fin 3)) (hu:dot u u=1) (a b:ℝ):
    Q4.sqNorm (actualQuaternionAxisValue u a b)=a^2+b^2:=by
  simp [actualQuaternionAxisValue,Q4.realQ,Q4.scale,Q4.add,Q4.one,Q4.sqNorm,Q4.ip,imag3,
    dot,Fin.sum_univ_succ] at hu ⊢
  nlinarith [congrArg (fun z=>b^2*z) hu]

theorem actualQuaternionAxisValue_mul (u:Vec (Fin 3)) (hu:dot u u=1) (a b c d:ℝ):
    Q4.mul (actualQuaternionAxisValue u a b) (actualQuaternionAxisValue u c d)=
      actualQuaternionAxisValue u (a*c-b*d) (a*d+b*c):=by
  apply Q4.extCoordinates <;>
    simp [actualQuaternionAxisValue,Q4.realQ,Q4.scale,Q4.add,Q4.one,Q4.mul,imag3,
      dot,Fin.sum_univ_succ] at hu ⊢
  · nlinarith [congrArg (fun z=>(b*d)*z) hu]
  · ring
  · ring
  · ring

theorem actualQuaternionAxisValue_conj (u:Vec (Fin 3)) (a b:ℝ):
    Q4.conj (actualQuaternionAxisValue u a b)=actualQuaternionAxisValue u a (-b):=by
  apply Q4.extCoordinates <;>
    simp [actualQuaternionAxisValue,Q4.realQ,Q4.scale,Q4.add,Q4.one,Q4.conj,imag3]

def actualQuaternionAxisGroup (u:Vec (Fin 3)) (hu:dot u u=1):Subgroup ActualUnitQuaternion where
  carrier:={q|∃ a b:ℝ,q.value=actualQuaternionAxisValue u a b}
  one_mem':=⟨1,0,by change Q4.one = _;apply Q4.extCoordinates <;> simp [actualQuaternionAxisValue,Q4.realQ,Q4.scale,Q4.add,Q4.one,imag3]⟩
  mul_mem':=by
    rintro p q ⟨a,b,ha⟩ ⟨c,d,hc⟩
    exact ⟨a*c-b*d,a*d+b*c,by
      change Q4.mul p.value q.value=_
      rw [ha,hc,actualQuaternionAxisValue_mul u hu]⟩
  inv_mem':=by
    rintro p ⟨a,b,ha⟩
    exact ⟨a,-b,by change Q4.conj p.value=_;rw [ha,actualQuaternionAxisValue_conj]⟩

theorem actualQuaternionExp_axis (u:Vec (Fin 3)) (r t:ℝ):
    ∃ a b:ℝ,qExpImaginary (Q4.scale r (imag3 u)) t=actualQuaternionAxisValue u a b:=by
  let ξ:=Q4.scale r (imag3 u)
  by_cases h:ξ=Q4.zero
  · refine ⟨1,0,?_⟩
    change qExpImaginary ξ t=_
    rw [qExpImaginary,if_pos h]
    apply Q4.extCoordinates <;> simp [actualQuaternionAxisValue,Q4.realQ,Q4.scale,Q4.add,Q4.one,imag3]
  · let s:=Real.sqrt (Q4.sqNorm ξ)
    refine ⟨Real.cos (s*t),Real.sin (s*t)*s⁻¹*r,?_⟩
    change qExpImaginary ξ t=_
    rw [qExpImaginary,if_neg h]
    apply Q4.extCoordinates <;>
      simp [actualQuaternionAxisValue,qUnitPhase,Q4.realQ,Q4.scale,Q4.add,Q4.one,imag3,ξ,s] <;> ring

theorem actualUnitQuaternionSubgroup_axisDirections
    (S:Subgroup ActualUnitQuaternion) [CompactSpace S] [ConnectedSpace S]
    (u:Vec (Fin 3)) (hu:dot u u=1)
    (h:(LinearMap.range (actualUnitQuaternionDirectionIm S))≤Submodule.span ℝ {u}):
    S≤actualQuaternionAxisGroup u hu:=by
  let D:=actualUnitQuaternionRestrictedEmbedding S
  let K:=(actualQuaternionAxisGroup u hu).comap S.subtype
  have hExp:Set.range (actualMatrixGroupExp D)⊆K:=by
    rintro _ ⟨v,rfl⟩
    obtain ⟨r,hr⟩:=Submodule.mem_span_singleton.mp (h ⟨v,rfl⟩)
    let ξ:=actualVecQuaternion ((id (α := ActualQuatEnd) v.val) actualQuaternionIdentityVec)
    have hξ:ξ=Q4.scale r (imag3 u):=by
      apply Q4.extCoordinates
      · simpa [ξ,actualVecQuaternion,Q4.scale,imag3] using actualUnitQuaternionDirection_imag S v
      · exact (congrFun hr 0).symm
      · exact (congrFun hr 1).symm
      · exact (congrFun hr 2).symm
    have he:=actualQuaternionExp_direction_groupValue S v
    change (actualMatrixGroupExp D v).val.value=qExpImaginary ξ 1 at he
    rw [hξ] at he
    rcases actualQuaternionExp_axis u r 1 with ⟨a,b,hab⟩
    exact ⟨a,b,he.trans hab⟩
  have hcl:=(Subgroup.closure_le K).mpr hExp
  rw [actualMatrixGroupExp_generate D] at hcl
  intro q hq
  exact hcl (Subgroup.mem_top (⟨q,hq⟩:S))

end
end HomogeneousRanders
