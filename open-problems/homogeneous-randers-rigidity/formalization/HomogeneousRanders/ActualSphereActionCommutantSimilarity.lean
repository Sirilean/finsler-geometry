import HomogeneousRanders.ActualSphereActionTransitiveCommutant

/-! For a transitive orthogonal real action every commuting
linear map is a similarity. Its symmetric part is scalar.
This establishes the positive norm on the commutant and the
elementary real Schur argument used in the classical sphere
action structure theorem. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace

theorem actualOrthogonal_preservesInner {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (U:E→ₗ[ℝ]E) (hU:∀ x,‖U x‖=‖x‖)
    (x y:E):inner ℝ (U x) (U y)=inner ℝ x y:=by
  have h1:=norm_add_sq_real (U x) (U y)
  have h2:=norm_add_sq_real x y
  rw [←map_add,hU,hU,hU] at h1
  linarith

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem actualLinearCommutant_similarity (A:Set (E→ₗ[ℝ]E))
    (hA:ActualOrthogonalTransitiveFamily A) {T:E→ₗ[ℝ]E}
    (hT:T∈ActualLinearCommutant A) (u:E) (hu:‖u‖=1):
    ∀ x:E,‖T x‖=‖T u‖*‖x‖:=by
  intro x
  by_cases hx:x=0
  · simp [hx]
  let v:=‖x‖⁻¹ • x
  obtain ⟨U,hU,hUv⟩:=hA.2 u v hu (actualUnitNormalize x hx)
  have ht:‖T v‖=‖T u‖:=by rw [←hUv,hT U hU u,hA.1 U hU]
  have hnv:‖x‖ • v=x:=by
    simp [v,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)]
  calc
    ‖T x‖=‖T (‖x‖ • v)‖:=by rw [hnv]
    _=‖x‖*‖T v‖:=by rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg x)]
    _=‖T u‖*‖x‖:=by rw [ht,mul_comm]

theorem actualLinearCommutant_similarityInner (A:Set (E→ₗ[ℝ]E))
    (hA:ActualOrthogonalTransitiveFamily A) {T:E→ₗ[ℝ]E}
    (hT:T∈ActualLinearCommutant A) (u:E) (hu:‖u‖=1) (x y:E):
    inner ℝ (T x) (T y)=‖T u‖^2 * inner ℝ x y:=by
  have h1:=norm_add_sq_real (T x) (T y)
  have h2:=norm_add_sq_real x y
  have hn:=actualLinearCommutant_similarity A hA hT u hu
  rw [←map_add,hn (x+y),hn x,hn y] at h1
  rw [mul_pow, h2] at h1
  linarith

theorem actualLinearCommutant_quadraticForm (A:Set (E→ₗ[ℝ]E))
    (hA:ActualOrthogonalTransitiveFamily A) {T:E→ₗ[ℝ]E}
    (hT:T∈ActualLinearCommutant A) (u:E) (hu:‖u‖=1):
    ∀ x:E,inner ℝ (T x) x=inner ℝ (T u) u*‖x‖^2:=by
  intro x
  by_cases hx:x=0
  · simp [hx]
  let v:=‖x‖⁻¹ • x
  obtain ⟨U,hU,hUv⟩:=hA.2 u v hu (actualUnitNormalize x hx)
  have ht:inner ℝ (T v) v=inner ℝ (T u) u:=by
    rw [←hUv,hT U hU u,actualOrthogonal_preservesInner U (hA.1 U hU)]
  have hnv:‖x‖ • v=x:=by
    simp [v,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)]
  calc
    inner ℝ (T x) x=inner ℝ (T (‖x‖ • v)) (‖x‖ • v):=by rw [hnv]
    _=‖x‖*(‖x‖*inner ℝ (T v) v):=by rw [map_smul,real_inner_smul_left,real_inner_smul_right]
    _=inner ℝ (T u) u*‖x‖^2:=by rw [ht];ring

theorem actualLinearCommutant_symmetricPart (A:Set (E→ₗ[ℝ]E))
    (hA:ActualOrthogonalTransitiveFamily A) {T:E→ₗ[ℝ]E}
    (hT:T∈ActualLinearCommutant A) (u:E) (hu:‖u‖=1) (x y:E):
    inner ℝ (T x) y+inner ℝ (T y) x=2*inner ℝ (T u) u*inner ℝ x y:=by
  have q:=actualLinearCommutant_quadraticForm A hA hT u hu
  have hxy:=q (x+y)
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,norm_add_sq_real,q x,q y] at hxy
  linarith

theorem actualLinearCommutant_selfAdjoint_scalar (A:Set (E→ₗ[ℝ]E))
    (hA:ActualOrthogonalTransitiveFamily A) {T:E→ₗ[ℝ]E}
    (hT:T∈ActualLinearCommutant A) (u:E) (hu:‖u‖=1)
    (hSym:∀ x y:E,inner ℝ (T x) y=inner ℝ x (T y)):
    T=inner ℝ (T u) u • LinearMap.id:=by
  ext x
  let c:=inner ℝ (T u) u
  have hv:∀ y:E,inner ℝ (T x) y=c*inner ℝ x y:=by
    intro y
    have h:=actualLinearCommutant_symmetricPart A hA hT u hu x y
    rw [hSym y x,real_inner_comm (T x) y] at h
    dsimp [c]
    linarith
  let z:=T x-c • x
  have hz:inner ℝ z z=0:=by
    change inner ℝ (T x-c • x) z=0
    rw [inner_sub_left,real_inner_smul_left,hv z,sub_self]
  have hz0:z=0:=by
    rw [real_inner_self_eq_norm_sq] at hz
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg z])
  exact sub_eq_zero.mp hz0

theorem actualLinearCommutant_unitNorm_mul (A:Set (E→ₗ[ℝ]E))
    (hA:ActualOrthogonalTransitiveFamily A) {S T:E→ₗ[ℝ]E}
    (hS:S∈ActualLinearCommutant A) (u:E) (hu:‖u‖=1):
    ‖(S.comp T) u‖=‖S u‖*‖T u‖:=
  actualLinearCommutant_similarity A hA hS u hu (T u)

end
end HomogeneousRanders
