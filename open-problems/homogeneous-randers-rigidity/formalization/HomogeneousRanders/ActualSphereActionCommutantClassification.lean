import HomogeneousRanders.ActualSphereActionCommutantQuaternionic

/-! Complete elementary real/complex/quaternionic alternative
for the commutant of a sphere-transitive orthogonal family.
It classifies the commuting algebra, not the acting group.
The latter still requires the deep Biller classification. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem actualLinearCommutant_normalizedImaginary (A:Set (E→ₗ[ℝ]E))
    (hA:ActualOrthogonalTransitiveFamily A) {T:E→ₗ[ℝ]E}
    (hT:T∈ActualLinearCommutant A) (sT:ActualSkewLinear T) (hT0:T≠0)
    (u:E) (hu:‖u‖=1):
    let J:=‖T u‖⁻¹ • T
    J∈ActualLinearCommutant A ∧ ActualSkewLinear J ∧ ‖J u‖=1:=by
  dsimp
  refine ⟨(ActualLinearCommutant A).smul_mem _ hT,actualSkewLinear_smul _ sT,?_⟩
  have hu0:u≠0:=by intro h;rw [h,norm_zero] at hu;norm_num at hu
  have hTu:T u≠0:=by
    intro h
    apply hu0
    exact actualLinearCommutant_nonzero_injective A hA hT hT0 (by simpa using h)
  change ‖‖T u‖⁻¹ • T u‖=1
  exact actualUnitNormalize (T u) hTu

theorem actualLinearCommutant_realComplexQuaternionic (A:Set (E→ₗ[ℝ]E))
    (hA:ActualOrthogonalTransitiveFamily A) (u:E) (hu:‖u‖=1):
    (∀ T∈ActualLinearCommutant A,∃ a:ℝ,T=a • LinearMap.id) ∨
    (∃ J:E→ₗ[ℝ]E,J∈ActualLinearCommutant A ∧ ActualSkewLinear J ∧
      ‖J u‖=1 ∧ J.comp J= -LinearMap.id ∧
      ∀ T∈ActualLinearCommutant A,∃ a b:ℝ,T=a • LinearMap.id+b • J) ∨
    (∃ J K:E→ₗ[ℝ]E,J∈ActualLinearCommutant A ∧ K∈ActualLinearCommutant A ∧
      ActualSkewLinear J ∧ ActualSkewLinear K ∧ ‖J u‖=1 ∧ ‖K u‖=1 ∧
      inner ℝ (J u) (K u)=0 ∧ J.comp J= -LinearMap.id ∧ K.comp K= -LinearMap.id ∧
      J.comp K= -(K.comp J) ∧
      ∀ T∈ActualLinearCommutant A,∃ a b c d:ℝ,T=a • LinearMap.id+b • J+c • K+d • J.comp K):=by
  classical
  by_cases hR:∀ T∈ActualLinearCommutant A,∃ a:ℝ,T=a • LinearMap.id
  · exact Or.inl hR
  push_neg at hR
  obtain ⟨T,hT,hTc⟩:=hR
  let R:=T-inner ℝ (T u) u • LinearMap.id
  have hR0:R≠0:=by
    intro h
    exact hTc (inner ℝ (T u) u) (sub_eq_zero.mp h)
  obtain ⟨hR,sR⟩:=actualLinearCommutant_skewProjection A hA hT u hu
  let J:=‖R u‖⁻¹ • R
  obtain ⟨hJ,sJ,hJn⟩:=actualLinearCommutant_normalizedImaginary A hA hR sR hR0 u hu
  have hJ2:J.comp J= -LinearMap.id:=by
    have hs : J.comp J = -(‖J u‖^2) • LinearMap.id := actualLinearCommutant_skewSquare A hA hJ sJ u hu
    have hn : ‖J u‖ = 1 := hJn
    rw [hn, one_pow, neg_one_smul] at hs
    exact hs
  by_cases hC:∀ T∈ActualLinearCommutant A,∃ a b:ℝ,T=a • LinearMap.id+b • J
  · exact Or.inr (Or.inl ⟨J,hJ,sJ,hJn,hJ2,hC⟩)
  right;right
  push_neg at hC
  obtain ⟨Q,hQ,hQc⟩:=hC
  let V:=Q-inner ℝ (Q u) u • LinearMap.id
  obtain ⟨hV,sV⟩:=actualLinearCommutant_skewProjection A hA hQ u hu
  let b:=inner ℝ (V u) (J u)
  let W:=V-b • J
  have hW:W∈ActualLinearCommutant A:=
    (ActualLinearCommutant A).sub_mem hV ((ActualLinearCommutant A).smul_mem _ hJ)
  have sW:ActualSkewLinear W:=by
    have he:W=V+(-b) • J:=by simp [W,sub_eq_add_neg,neg_smul]
    rw [he]
    exact actualSkewLinear_add sV (actualSkewLinear_smul _ sJ)
  have hW0:W≠0:=by
    intro h
    have he:V=b • J:=sub_eq_zero.mp h
    have hf:Q=inner ℝ (Q u) u • LinearMap.id+b • J:=by
      have hq:=sub_eq_iff_eq_add.mp he
      exact hq.trans (add_comm _ _)
    exact hQc _ _ hf
  let K:=‖W u‖⁻¹ • W
  obtain ⟨hK,sK,hKn⟩:=actualLinearCommutant_normalizedImaginary A hA hW sW hW0 u hu
  have hJK:inner ℝ (J u) (K u)=0:=by
    change inner ℝ (J u) (‖W u‖⁻¹ • (V u-b • J u))=0
    rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      hJn,one_pow,mul_one,real_inner_comm (V u) (J u)]
    simp [b]
  have hK2:K.comp K= -LinearMap.id:=by
    have hs : K.comp K = -(‖K u‖^2) • LinearMap.id := actualLinearCommutant_skewSquare A hA hK sK u hu
    have hn : ‖K u‖ = 1 := hKn
    rw [hn, one_pow, neg_one_smul] at hs
    exact hs
  have hAnti:=actualLinearCommutant_skewOrthogonal_anticommute A hA hJ hK sJ sK u hu hJK
  refine ⟨J,K,hJ,hK,sJ,sK,hJn,hKn,hJK,hJ2,hK2,hAnti,?_⟩
  exact fun S hS=>actualLinearCommutant_quaternionicGroup_span A hA hJ hK sJ sK u hu hJn hKn hJK S hS

end
end HomogeneousRanders
