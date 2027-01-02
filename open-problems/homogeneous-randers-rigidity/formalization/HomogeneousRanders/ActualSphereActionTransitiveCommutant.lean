import HomogeneousRanders.ActualSphereActionBillerHypotheses

/-! Elementary representation-theoretic part of the standard
sphere-action theorem. A linear orthogonal action transitive
on the unit sphere is irreducible over the reals. Its
commutant consists of invertible nonzero operators, and
self-adjoint commuting operators are scalar. These are proved
here from transitivity, not from a classification of groups. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set

section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def ActualOrthogonalTransitiveFamily (A:Set (E→ₗ[ℝ]E)):Prop:=
  (∀ U∈A,∀ x,‖U x‖=‖x‖) ∧
  (∀ x y:E,‖x‖=1→‖y‖=1→∃ U∈A,U x=y)

def ActualLinearCommutant (A:Set (E→ₗ[ℝ]E)):Submodule ℝ (E→ₗ[ℝ]E) where
  carrier:={T|∀ U∈A,∀ x,T (U x)=U (T x)}
  zero_mem':=by simp
  add_mem':=by
    intro S T hS hT U hU x
    change S (U x)+T (U x)=U (S x+T x)
    rw [map_add,hS U hU x,hT U hU x]
  smul_mem':=by
    intro r T hT U hU x
    change r • T (U x)=U (r • T x)
    rw [map_smul,hT U hU x]

end

theorem actualLinearCommutant_id {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A:Set (E→ₗ[ℝ]E)):
    LinearMap.id∈ActualLinearCommutant A:=by
  intro U hU x
  rfl

theorem actualLinearCommutant_comp {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A:Set (E→ₗ[ℝ]E)) {S T:E→ₗ[ℝ]E}
    (hS:S∈ActualLinearCommutant A) (hT:T∈ActualLinearCommutant A):
    S.comp T∈ActualLinearCommutant A:=by
  intro U hU x
  change S (T (U x))=U (S (T x))
  rw [hT U hU x,hS U hU (T x)]

theorem actualUnitNormalize {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (x:E) (hx:x≠0):
    ‖‖x‖⁻¹ • x‖=1:=by
  have h:0<‖x‖:=norm_pos_iff.mpr hx
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']

theorem actualOrthogonalTransitive_irreducible {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A:Set (E→ₗ[ℝ]E))
    (hA:ActualOrthogonalTransitiveFamily A)
    (W:Submodule ℝ E) (hW:∀ U∈A,∀ x∈W,U x∈W):
    W=⊥ ∨ W=⊤:=by
  by_cases hzero:W=⊥
  · exact Or.inl hzero
  right
  obtain ⟨x,hx,hx0⟩:=(Submodule.ne_bot_iff W).mp hzero
  let u:=‖x‖⁻¹ • x
  have hu:u∈W:=W.smul_mem _ hx
  have hun:‖u‖=1:=actualUnitNormalize x hx0
  apply top_unique
  intro y hy
  by_cases hy0:y=0
  · rw [hy0];exact W.zero_mem
  let v:=‖y‖⁻¹ • y
  have hvn:‖v‖=1:=actualUnitNormalize y hy0
  obtain ⟨U,hU,hUv⟩:=hA.2 u v hun hvn
  have hv:v∈W:=hUv ▸ hW U hU u hu
  have hy':‖y‖ • v∈W:=W.smul_mem _ hv
  have hny:‖y‖≠0:=norm_ne_zero_iff.mpr hy0
  simpa only [v,smul_smul,mul_inv_cancel₀ hny,one_smul] using hy'

theorem actualLinearCommutant_nonzero_injective {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A:Set (E→ₗ[ℝ]E))
    (hA:ActualOrthogonalTransitiveFamily A) {T:E→ₗ[ℝ]E}
    (hT:T∈ActualLinearCommutant A) (hT0:T≠0):
    Function.Injective T:=by
  have hInv:∀ U∈A,∀ x∈(LinearMap.ker T),U x∈(LinearMap.ker T):=by
    intro U hU x hx
    change T x=0 at hx
    change T (U x)=0
    rw [hT U hU x,hx,map_zero]
  rcases actualOrthogonalTransitive_irreducible A hA (LinearMap.ker T) hInv with hk|hk
  · exact LinearMap.ker_eq_bot.mp hk
  · exact False.elim (hT0 (LinearMap.ker_eq_top.mp hk))

theorem actualLinearCommutant_nonzero_bijective {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A:Set (E→ₗ[ℝ]E))
    (hA:ActualOrthogonalTransitiveFamily A) {T:E→ₗ[ℝ]E}
    (hT:T∈ActualLinearCommutant A) (hT0:T≠0):
    Function.Bijective T:=
  ⟨actualLinearCommutant_nonzero_injective A hA hT hT0,
    (LinearMap.injective_iff_surjective).mp
      (actualLinearCommutant_nonzero_injective A hA hT hT0)⟩

theorem actualLinearCommutant_nonzero_inverse {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A:Set (E→ₗ[ℝ]E))
    (hA:ActualOrthogonalTransitiveFamily A) {T:E→ₗ[ℝ]E}
    (hT:T∈ActualLinearCommutant A) (hT0:T≠0):
    ∃ S:E→ₗ[ℝ]E,S∈ActualLinearCommutant A ∧
      S.comp T=LinearMap.id ∧ T.comp S=LinearMap.id:=by
  let Q:=LinearEquiv.ofBijective T (actualLinearCommutant_nonzero_bijective A hA hT hT0)
  let S:=Q.symm.toLinearMap
  refine ⟨S,?_,?_,?_⟩
  · intro U hU x
    apply Q.injective
    change T (Q.symm (U x))=T (U (Q.symm x))
    rw [hT U hU (Q.symm x)]
    change Q (Q.symm (U x))=U (Q (Q.symm x))
    simp
  · ext x;exact Q.symm_apply_apply x
  · ext x;exact Q.apply_symm_apply x

theorem actualLinearCommutant_free_nonzero {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A:Set (E→ₗ[ℝ]E))
    (hA:ActualOrthogonalTransitiveFamily A) {T:E→ₗ[ℝ]E}
    (hT:T∈ActualLinearCommutant A) {x:E} (hx:x≠0) (hfix:T x=x):
    T=LinearMap.id:=by
  by_contra h
  have hn:T-LinearMap.id≠0:=sub_ne_zero.mpr h
  have hC:T-LinearMap.id∈ActualLinearCommutant A:=
    (ActualLinearCommutant A).sub_mem hT (actualLinearCommutant_id A)
  have hi:=actualLinearCommutant_nonzero_injective A hA hC hn
  apply hx
  apply hi
  change T x-x=T 0-(0:E)
  rw [hfix,sub_self,map_zero,sub_self]

end
end HomogeneousRanders
