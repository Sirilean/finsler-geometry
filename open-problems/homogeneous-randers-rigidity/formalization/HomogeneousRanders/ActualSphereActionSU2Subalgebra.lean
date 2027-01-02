import HomogeneousRanders.SU2OrientedBasis
import HomogeneousRanders.ActualSU2RotatedCoordinates

/-! Classification of real linear subspaces of the actual
imaginary quaternion Lie algebra closed under commutators.
Two independent directions produce a third by cross product,
and the oriented orthonormal basis spans the entire space.
Thus no two-dimensional proper Lie subalgebra is possible. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology

theorem actualSU2Cross_dot_left (u v:Vec (Fin 3)):dot u (su2BodyCross u v)=0:=by
  simp [su2BodyCross,imagCoordinates,imag3,Q4.cross,dot,Fin.sum_univ_succ]
  ring

theorem actualSU2Cross_dot_right (u v:Vec (Fin 3)):dot v (su2BodyCross u v)=0:=by
  simp [su2BodyCross,imagCoordinates,imag3,Q4.cross,dot,Fin.sum_univ_succ]
  ring

theorem actualSU2Cross_dot_norm (u v:Vec (Fin 3)):
    dot (su2BodyCross u v) (su2BodyCross u v)=dot u u*dot v v-(dot u v)^2:=by
  simp [su2BodyCross,imagCoordinates,imag3,Q4.cross,dot,Fin.sum_univ_succ]
  ring

theorem actualSU2CrossSubspace_full_of_independent (L:Submodule ℝ (Vec (Fin 3)))
    (hL:∀ u∈L,∀ v∈L,su2BodyCross u v∈L)
    (u v:Vec (Fin 3)) (hu:u∈L) (hv:v∈L) (hu0:u≠0)
    (hFree:∀ a:ℝ,a • u≠v):L=⊤:=by
  let w:=v-(dot u v/dot u u) • u
  have hU:0<dot u u:=roundDotSelfPositive u hu0
  have hw:w∈L:=L.sub_mem hv (L.smul_mem _ hu)
  have hw0:w≠0:=by
    intro he
    exact hFree _ (sub_eq_zero.mp he).symm
  have hW:0<dot w w:=roundDotSelfPositive w hw0
  have huw:dot u w=0:=by
    unfold w
    rw [dotSubRight,dotSmulRight,div_mul_cancel₀ _ hU.ne',sub_self]
  let e:=((Real.sqrt (dot u u))⁻¹) • u
  let f:=((Real.sqrt (dot w w))⁻¹) • w
  have he:e∈L:=L.smul_mem _ hu
  have hf:f∈L:=L.smul_mem _ hw
  have e1:dot e e=1:=by
    unfold e
    rw [dotSmulLeft,dotSmulRight]
    have hd:Real.sqrt (dot u u)≠0:=(Real.sqrt_pos.mpr hU).ne'
    field_simp [hd]
    nlinarith [Real.sq_sqrt hU.le]
  have f1:dot f f=1:=by
    unfold f
    rw [dotSmulLeft,dotSmulRight]
    have hd:Real.sqrt (dot w w)≠0:=(Real.sqrt_pos.mpr hW).ne'
    field_simp [hd]
    nlinarith [Real.sq_sqrt hW.le]
  have hef:dot e f=0:=by
    unfold e f
    rw [dotSmulLeft,dotSmulRight,huw,mul_zero,mul_zero]
  let z:=su2BodyCross e f
  have hz:z∈L:=hL e he f hf
  have hz1:dot z z=1:=by unfold z;rw [actualSU2Cross_dot_norm,e1,f1,hef];norm_num
  apply top_unique
  intro x hx
  let y:=x-(dot z x) • z
  have hy:dot z y=0:=by
    unfold y
    rw [dotSubRight,dotSmulRight,hz1,mul_one,sub_self]
  have hyE:=su2OrientedPlaneSpan z e f y hz1 e1 f1 hef rfl hy
  have hyL:y∈L:=by rw [hyE];exact L.add_mem (L.smul_mem _ he) (L.smul_mem _ hf)
  have hxEq:x=y+(dot z x) • z:=by unfold y;abel
  rw [hxEq]
  exact L.add_mem hyL (L.smul_mem _ hz)

theorem actualSU2CrossSubspace_classify (L:Submodule ℝ (Vec (Fin 3)))
    (hL:∀ u∈L,∀ v∈L,su2BodyCross u v∈L):
    L=⊥ ∨ (∃ u:Vec (Fin 3),u≠0∧L=Submodule.span ℝ {u}) ∨ L=⊤:=by
  by_cases hbot:L=⊥
  · exact Or.inl hbot
  have hExist:∃ u:Vec (Fin 3),u∈L∧u≠0:=by
    by_contra! h
    apply hbot
    apply le_antisymm _ bot_le
    intro u hu
    rw [h u hu]
    exact Submodule.zero_mem _
  obtain ⟨u,hu,hu0⟩:=hExist
  by_cases hLine:∀ v∈L,∃ a:ℝ,a • u=v
  · refine Or.inr (Or.inl ⟨u,hu0,le_antisymm ?_ ?_⟩)
    · intro v hv
      exact Submodule.mem_span_singleton.mpr (hLine v hv)
    · exact Submodule.span_le.mpr (singleton_subset_iff.mpr hu)
  · push_neg at hLine
    obtain ⟨v,hv,hFree⟩:=hLine
    exact Or.inr (Or.inr (actualSU2CrossSubspace_full_of_independent L hL u v hu hv hu0 hFree))

end
end HomogeneousRanders
