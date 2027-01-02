import HomogeneousRanders.ActualSphereActionCommutantUnitGroups

/-! Any commuting operator which also commutes with a fixed
normalized imaginary direction is in the corresponding real
two-dimensional complex algebra. Consequently an abelian
subgroup of the orthogonal commutant containing a non-real
element is confined to one circle, even in the quaternionic
case. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem actualCommutant_complexCentralizer (A:Set (E→ₗ[ℝ]E))
    (hA:ActualOrthogonalTransitiveFamily A) {J T:E→ₗ[ℝ]E}
    (hJ:J∈ActualLinearCommutant A) (sJ:ActualSkewLinear J)
    (hT:T∈ActualLinearCommutant A) (u:E) (hu:‖u‖=1) (hJn:‖J u‖=1)
    (hJT:J.comp T=T.comp J):
    ∃ a b:ℝ,T=a • LinearMap.id+b • J:=by
  let a:=inner ℝ (T u) u
  let R:=T-a • LinearMap.id
  obtain ⟨hR,sR⟩:=actualLinearCommutant_skewProjection A hA hT u hu
  let b:=inner ℝ (R u) (J u)
  let M:=R-b • J
  have hM:M∈ActualLinearCommutant A:=
    (ActualLinearCommutant A).sub_mem hR ((ActualLinearCommutant A).smul_mem b hJ)
  have sM:ActualSkewLinear M:=by
    rw [show M=R+(-b) • J by simp [M,sub_eq_add_neg,neg_smul]]
    exact actualSkewLinear_add sR (actualSkewLinear_smul _ sJ)
  have hMJ:inner ℝ (M u) (J u)=0:=by
    change inner ℝ (R u-b • J u) (J u)=0
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hJn,one_pow,mul_one]
    simp [b]
  have hAnti:=actualLinearCommutant_skewOrthogonal_anticommute A hA hM hJ sM sJ u hu hMJ
  have hComm:J.comp M=M.comp J:=by
    ext x
    change J (T x-a • x-b • J x)=T (J x)-a • J x-b • J (J x)
    have h:=congrArg (fun L:E→ₗ[ℝ]E=>L x) hJT
    change J (T x)=T (J x) at h
    rw [map_sub,map_sub,map_smul,map_smul,h]
  have hJ0:J≠0:=by
    intro h
    rw [h,LinearMap.zero_apply,norm_zero] at hJn
    norm_num at hJn
  have hJi:=actualLinearCommutant_nonzero_injective A hA hJ hJ0
  have hM0:M=0:=by
    ext x
    have hc:=congrArg (fun L:E→ₗ[ℝ]E=>L x) hComm
    have ha:=congrArg (fun L:E→ₗ[ℝ]E=>L x) hAnti
    change J (M x)=M (J x) at hc
    change M (J x)=-J (M x) at ha
    have hz:J (M x)=0:=by
      have h2:(2:ℝ) • J (M x)=0:=by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (hc.trans ha)
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    apply hJi
    simpa using hz
  refine ⟨a,b,?_⟩
  have he:R=b • J:=sub_eq_zero.mp hM0
  have hf:T=b • J+a • LinearMap.id:=sub_eq_iff_eq_add.mp he
  rw [hf,add_comm]

theorem actualCommutant_abelianFamily_circle (A:Set (E→ₗ[ℝ]E))
    (hA:ActualOrthogonalTransitiveFamily A) (B:Set (E→ₗ[ℝ]E))
    (hB:∀ T∈B,T∈ActualLinearCommutant A)
    (hNorm:∀ T∈B,∀ x:E,‖T x‖=‖x‖)
    (hComm:∀ S∈B,∀ T∈B,S.comp T=T.comp S) (u:E) (hu:‖u‖=1):
    (∀ T∈B,T=LinearMap.id ∨ T= -LinearMap.id) ∨
    (∃ J:E→ₗ[ℝ]E,J∈ActualLinearCommutant A ∧ ActualSkewLinear J ∧ ‖J u‖=1 ∧
      J.comp J= -LinearMap.id ∧
      ∀ T∈B,∃ a b:ℝ,a^2+b^2=1 ∧ T=a • LinearMap.id+b • J):=by
  classical
  by_cases hR:∀ T∈B,∃ a:ℝ,T=a • LinearMap.id
  · left
    intro T hT
    obtain ⟨a,rfl⟩:=hR T hT
    have hn:=hNorm (a • (LinearMap.id:E→ₗ[ℝ]E)) hT u
    change ‖a • u‖=‖u‖ at hn
    rw [norm_smul,Real.norm_eq_abs,hu,mul_one] at hn
    rcases eq_or_ne a 1 with rfl|ha
    · simp
    · right
      have hneg:a=(-1:ℝ):=by
        have hs: a^2=1:=by rw [←sq_abs,hn,one_pow]
        rcases mul_eq_zero.mp (show (a-1)*(a+1)=0 by nlinarith) with h|h
        · exact False.elim (ha (sub_eq_zero.mp h))
        · linarith
      rw [hneg,neg_one_smul]
  right
  push_neg at hR
  obtain ⟨S,hS,hSc⟩:=hR
  let R:=S-inner ℝ (S u) u • LinearMap.id
  have hR0:R≠0:=fun h=>hSc _ (sub_eq_zero.mp h)
  obtain ⟨hR,sR⟩:=actualLinearCommutant_skewProjection A hA (hB S hS) u hu
  let J:=‖R u‖⁻¹ • R
  obtain ⟨hJ,sJ,hJn⟩:=actualLinearCommutant_normalizedImaginary A hA hR sR hR0 u hu
  refine ⟨J,hJ,sJ,hJn,?_,?_⟩
  · change ‖J u‖ = 1 at hJn
    simpa only [hJn,one_pow,one_smul,neg_smul] using actualLinearCommutant_skewSquare A hA (T:=J) hJ sJ u hu
  intro T hT
  have hc:J.comp T=T.comp J:=by
    ext x
    change ‖R u‖⁻¹ • (S (T x)-inner ℝ (S u) u • T x)=
      T (‖R u‖⁻¹ • (S x-inner ℝ (S u) u • x))
    rw [map_smul,map_sub,map_smul]
    have h:=congrArg (fun L:E→ₗ[ℝ]E=>L x) (hComm S hS T hT)
    change S (T x)=T (S x) at h
    rw [h]
  obtain ⟨a,b,he⟩:=actualCommutant_complexCentralizer A hA hJ sJ (hB T hT) u hu hJn hc
  refine ⟨a,b,?_,he⟩
  have hn:=actualCommutant_complexNorm u hu sJ hJn a b
  rw [←he,hNorm T hT u,hu,one_pow] at hn
  exact hn.symm

end
end HomogeneousRanders
