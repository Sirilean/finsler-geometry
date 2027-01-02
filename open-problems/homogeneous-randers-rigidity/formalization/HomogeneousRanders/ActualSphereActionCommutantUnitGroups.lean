import HomogeneousRanders.ActualSphereActionCommutantClassification

/-! Exact coefficient norms in the real, complex and
quaternionic centralizer cases. Orthogonal commuting
operators are precisely the unit coefficient spheres,
with the previously established multiplication relations. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
theorem actualLinearCommutant_orthogonal_iff_evalUnit {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A:Set (E→ₗ[ℝ]E))
    (hA:ActualOrthogonalTransitiveFamily A) {T:E→ₗ[ℝ]E}
    (hT:T∈ActualLinearCommutant A) (u:E) (hu:‖u‖=1):
    (∀ x:E,‖T x‖=‖x‖) ↔ ‖T u‖=1:=by
  constructor
  · intro h
    rw [h,hu]
  · intro h x
    rw [actualLinearCommutant_similarity A hA hT u hu,h,one_mul]

theorem actualCommutant_complexNorm {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (u:E) (hu:‖u‖=1) {J:E→ₗ[ℝ]E}
    (sJ:ActualSkewLinear J) (hJn:‖J u‖=1) (a b:ℝ):
    ‖(a • LinearMap.id+b • J : E→ₗ[ℝ]E) u‖^2=a^2+b^2:=by
  change ‖a • u+b • J u‖^2=_
  have h:=actualSkewLinear_eval_orthogonal sJ u
  rw [norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm (J u) u,h,hu,hJn,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs]
  rw [sq_abs,sq_abs]
  ring

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem actualCommutant_quaternionNorm (A:Set (E→ₗ[ℝ]E))
    (hA:ActualOrthogonalTransitiveFamily A) {J K:E→ₗ[ℝ]E}
    (hJ:J∈ActualLinearCommutant A) (hK:K∈ActualLinearCommutant A)
    (sJ:ActualSkewLinear J) (sK:ActualSkewLinear K)
    (u:E) (hu:‖u‖=1) (hJn:‖J u‖=1) (hKn:‖K u‖=1)
    (hJK:inner ℝ (J u) (K u)=0) (a b c d:ℝ):
    ‖(a • LinearMap.id+b • J+c • K+d • J.comp K : E→ₗ[ℝ]E) u‖^2=
      a^2+b^2+c^2+d^2:=by
  let L:=J.comp K
  have hL:=actualLinearCommutant_quaternionicTriple A hA hJ hK sJ sK u hu hJn hKn hJK
  have hJu:=actualSkewLinear_eval_orthogonal sJ u
  have hKu:=actualSkewLinear_eval_orthogonal sK u
  have huJ:inner ℝ u (J u)=0:=by rwa [real_inner_comm]
  have huK:inner ℝ u (K u)=0:=by rwa [real_inner_comm]
  have hLu : ‖L u‖ = 1 := hL.2.2.1
  have huL:inner ℝ u (L u)=0:=by rw [real_inner_comm];exact hL.2.2.2.1
  have hJL:inner ℝ (J u) (L u)=0:=by rw [real_inner_comm];exact hL.2.2.2.2.1
  have hKL:inner ℝ (K u) (L u)=0:=by rw [real_inner_comm];exact hL.2.2.2.2.2
  change ‖a • u+b • J u+c • K u+d • L u‖^2=_
  simp only [norm_add_sq_real,inner_add_left,real_inner_smul_left,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,hu,hJn,hKn,hLu,huJ,huK,huL,hJK,hJL,hKL,
    mul_zero,add_zero,mul_one,sq_abs]

theorem actualCommutant_quaternionCoefficients_unique (A:Set (E→ₗ[ℝ]E))
    (hA:ActualOrthogonalTransitiveFamily A) {J K:E→ₗ[ℝ]E}
    (hJ:J∈ActualLinearCommutant A) (hK:K∈ActualLinearCommutant A)
    (sJ:ActualSkewLinear J) (sK:ActualSkewLinear K)
    (u:E) (hu:‖u‖=1) (hJn:‖J u‖=1) (hKn:‖K u‖=1)
    (hJK:inner ℝ (J u) (K u)=0) {a b c d a' b' c' d':ℝ}
    (h:a • LinearMap.id+b • J+c • K+d • J.comp K=
      a' • LinearMap.id+b' • J+c' • K+d' • J.comp K):
    a=a' ∧ b=b' ∧ c=c' ∧ d=d':=by
  have h0:(a-a') • (LinearMap.id:E→ₗ[ℝ]E)+(b-b') • J+
    (c-c') • K+(d-d') • J.comp K=0:=by
    simp only [sub_smul]
    rw [sub_add_sub_comm, sub_add_sub_comm, sub_add_sub_comm, h, sub_self]
  have hn:=actualCommutant_quaternionNorm A hA hJ hK sJ sK u hu hJn hKn hJK
    (a-a') (b-b') (c-c') (d-d')
  rw [h0,LinearMap.zero_apply,norm_zero,zero_pow (by norm_num)] at hn
  have ha:a-a'=0:=by nlinarith [sq_nonneg (b-b'),sq_nonneg (c-c'),sq_nonneg (d-d')]
  have hb:b-b'=0:=by nlinarith [sq_nonneg (a-a'),sq_nonneg (c-c'),sq_nonneg (d-d')]
  have hc:c-c'=0:=by nlinarith [sq_nonneg (a-a'),sq_nonneg (b-b'),sq_nonneg (d-d')]
  have hd:d-d'=0:=by nlinarith [sq_nonneg (a-a'),sq_nonneg (b-b'),sq_nonneg (c-c')]
  exact ⟨sub_eq_zero.mp ha,sub_eq_zero.mp hb,sub_eq_zero.mp hc,sub_eq_zero.mp hd⟩

theorem actualCommutant_quaternionUnitSphere (A:Set (E→ₗ[ℝ]E))
    (hA:ActualOrthogonalTransitiveFamily A) {J K:E→ₗ[ℝ]E}
    (hJ:J∈ActualLinearCommutant A) (hK:K∈ActualLinearCommutant A)
    (sJ:ActualSkewLinear J) (sK:ActualSkewLinear K)
    (u:E) (hu:‖u‖=1) (hJn:‖J u‖=1) (hKn:‖K u‖=1)
    (hJK:inner ℝ (J u) (K u)=0) (a b c d:ℝ):
    (∀ x:E,‖(a • LinearMap.id+b • J+c • K+d • J.comp K : E→ₗ[ℝ]E) x‖=‖x‖)↔
      a^2+b^2+c^2+d^2=1:=by
  let T:=a • (LinearMap.id:E→ₗ[ℝ]E)+b • J+c • K+d • J.comp K
  have hT:T∈ActualLinearCommutant A:=(ActualLinearCommutant A).add_mem
    ((ActualLinearCommutant A).add_mem ((ActualLinearCommutant A).add_mem
      ((ActualLinearCommutant A).smul_mem a (actualLinearCommutant_id A))
      ((ActualLinearCommutant A).smul_mem b hJ)) ((ActualLinearCommutant A).smul_mem c hK))
    ((ActualLinearCommutant A).smul_mem d (actualLinearCommutant_comp A hJ hK))
  change (∀ x:E,‖T x‖=‖x‖)↔_
  rw [actualLinearCommutant_orthogonal_iff_evalUnit A hA hT u hu]
  have hn:=actualCommutant_quaternionNorm A hA hJ hK sJ sK u hu hJn hKn hJK a b c d
  change ‖T u‖^2=_ at hn
  constructor
  · intro h;rw [h,one_pow] at hn;exact hn.symm
  · intro h;rw [h] at hn;nlinarith [norm_nonneg (T u)]

end
end HomogeneousRanders
