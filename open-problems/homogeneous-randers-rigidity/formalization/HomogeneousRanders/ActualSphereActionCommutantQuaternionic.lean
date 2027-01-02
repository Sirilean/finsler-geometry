import HomogeneousRanders.ActualSphereActionCommutantSkew

/-! Associativity and the imaginary anticommutator give the
quaternionic obstruction to a fourth independent imaginary
direction. This is the real division-algebra centralizer
part of the classical classification, independent of its
list of almost simple sphere-transitive groups. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace

theorem actualSkewLinear_comp_of_anticommute {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {J K:E→ₗ[ℝ]E}
    (hJ:ActualSkewLinear J) (hK:ActualSkewLinear K)
    (hJK:J.comp K=-(K.comp J)):ActualSkewLinear (J.comp K):=by
  intro x y
  change inner ℝ (J (K x)) y=-inner ℝ x (J (K y))
  rw [hJ,hK,neg_neg]
  rw [show K (J y)=-J (K y) from by
    have h:=congrArg (fun T:E→ₗ[ℝ]E=>T y) hJK
    change J (K y)=-K (J y) at h
    rw [h,neg_neg]]
  rw [inner_neg_right]

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem actualLinearCommutant_quaternionicTriple (A:Set (E→ₗ[ℝ]E))
    (hA:ActualOrthogonalTransitiveFamily A) {J K:E→ₗ[ℝ]E}
    (hJ:J∈ActualLinearCommutant A) (hK:K∈ActualLinearCommutant A)
    (sJ:ActualSkewLinear J) (sK:ActualSkewLinear K)
    (u:E) (hu:‖u‖=1) (hJn:‖J u‖=1) (hKn:‖K u‖=1)
    (hJK:inner ℝ (J u) (K u)=0):
    let L:=J.comp K
    L∈ActualLinearCommutant A ∧ ActualSkewLinear L ∧ ‖L u‖=1 ∧
      inner ℝ (L u) u=0 ∧ inner ℝ (L u) (J u)=0 ∧ inner ℝ (L u) (K u)=0:=by
  dsimp
  have ha:=actualLinearCommutant_skewOrthogonal_anticommute A hA hJ hK sJ sK u hu hJK
  have hs:=actualSkewLinear_comp_of_anticommute sJ sK ha
  refine ⟨actualLinearCommutant_comp A hJ hK,hs,?_,actualSkewLinear_eval_orthogonal hs u,?_,?_⟩
  · rw [actualLinearCommutant_similarity A hA hJ u hu (K u),hJn,hKn,mul_one]
  · change inner ℝ (J (K u)) (J u)=0
    rw [actualLinearCommutant_similarityInner A hA hJ u hu,hJn,one_pow,one_mul]
    exact actualSkewLinear_eval_orthogonal sK u
  · exact actualSkewLinear_eval_orthogonal sJ (K u)

theorem actualLinearCommutant_noFourthImaginary (A:Set (E→ₗ[ℝ]E))
    (hA:ActualOrthogonalTransitiveFamily A) {J K M:E→ₗ[ℝ]E}
    (hJ:J∈ActualLinearCommutant A) (hK:K∈ActualLinearCommutant A)
    (hM:M∈ActualLinearCommutant A) (sJ:ActualSkewLinear J)
    (sK:ActualSkewLinear K) (sM:ActualSkewLinear M)
    (u:E) (hu:‖u‖=1) (hJn:‖J u‖=1) (hKn:‖K u‖=1)
    (hJK:inner ℝ (J u) (K u)=0)
    (hMJ:inner ℝ (M u) (J u)=0) (hMK:inner ℝ (M u) (K u)=0)
    (hML:inner ℝ (M u) ((J.comp K) u)=0):M=0:=by
  have hL:=actualLinearCommutant_quaternionicTriple A hA hJ hK sJ sK u hu hJn hKn hJK
  have hMJ' := actualLinearCommutant_skewOrthogonal_anticommute A hA hM hJ sM sJ u hu hMJ
  have hMK' := actualLinearCommutant_skewOrthogonal_anticommute A hA hM hK sM sK u hu hMK
  have hML' := actualLinearCommutant_skewOrthogonal_anticommute A hA hM hL.1 sM hL.2.1 u hu hML
  have hJ0:J≠0:=by intro h;rw [h,LinearMap.zero_apply,norm_zero] at hJn;norm_num at hJn
  have hK0:K≠0:=by intro h;rw [h,LinearMap.zero_apply,norm_zero] at hKn;norm_num at hKn
  have hJi:=actualLinearCommutant_nonzero_injective A hA hJ hJ0
  have hKi:=actualLinearCommutant_nonzero_injective A hA hK hK0
  ext x
  have hJx:∀ y:E,M (J y)=-J (M y):=fun y=>congrArg (fun T:E→ₗ[ℝ]E=>T y) hMJ'
  have hKx:∀ y:E,M (K y)=-K (M y):=fun y=>congrArg (fun T:E→ₗ[ℝ]E=>T y) hMK'
  have hLx:M (J (K x))=-J (K (M x)):=congrArg (fun T:E→ₗ[ℝ]E=>T x) hML'
  rw [hJx (K x),hKx x,map_neg,neg_neg] at hLx
  have hz:J (K (M x))=0:=by
    have h2:(2:ℝ) • J (K (M x))=0:=by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hLx
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  apply hKi
  apply hJi
  simpa using hz

theorem actualLinearCommutant_quaternionicGroup_span (A:Set (E→ₗ[ℝ]E))
    (hA:ActualOrthogonalTransitiveFamily A) {J K:E→ₗ[ℝ]E}
    (hJ:J∈ActualLinearCommutant A) (hK:K∈ActualLinearCommutant A)
    (sJ:ActualSkewLinear J) (sK:ActualSkewLinear K)
    (u:E) (hu:‖u‖=1) (hJn:‖J u‖=1) (hKn:‖K u‖=1)
    (hJK:inner ℝ (J u) (K u)=0)
    (T:E→ₗ[ℝ]E) (hT:T∈ActualLinearCommutant A):
    ∃ a b c d:ℝ,T=a • LinearMap.id+b • J+c • K+d • J.comp K:=by
  let L:=J.comp K
  have hL:=actualLinearCommutant_quaternionicTriple A hA hJ hK sJ sK u hu hJn hKn hJK
  let a:=inner ℝ (T u) u
  let R:=T-a • LinearMap.id
  obtain ⟨hR,sR⟩:=actualLinearCommutant_skewProjection A hA hT u hu
  let b:=inner ℝ (R u) (J u)
  let c:=inner ℝ (R u) (K u)
  let d:=inner ℝ (R u) (L u)
  let M:=R-(b • J+c • K+d • L)
  have hM:M∈ActualLinearCommutant A:=
    (ActualLinearCommutant A).sub_mem hR ((ActualLinearCommutant A).add_mem
      ((ActualLinearCommutant A).add_mem ((ActualLinearCommutant A).smul_mem b hJ)
        ((ActualLinearCommutant A).smul_mem c hK)) ((ActualLinearCommutant A).smul_mem d hL.1))
  have sM:ActualSkewLinear M:=by
    rw [show M=R+(-1:ℝ) • (b • J+c • K+d • L) by simp only [M,neg_one_smul,sub_eq_add_neg]]
    exact actualSkewLinear_add sR (actualSkewLinear_smul _ (actualSkewLinear_add
      (actualSkewLinear_add (actualSkewLinear_smul _ sJ) (actualSkewLinear_smul _ sK))
      (actualSkewLinear_smul _ hL.2.1)))
  have hJu:inner ℝ (J u) (J u)=1:=by rw [real_inner_self_eq_norm_sq,hJn,one_pow]
  have hKu:inner ℝ (K u) (K u)=1:=by rw [real_inner_self_eq_norm_sq,hKn,one_pow]
  have hLu:inner ℝ (L u) (L u)=1:=by rw [real_inner_self_eq_norm_sq,hL.2.2.1,one_pow]
  have hKJ:inner ℝ (K u) (J u)=0:=by rwa [real_inner_comm]
  have hLJ:inner ℝ (L u) (J u)=0:=hL.2.2.2.2.1
  have hLK:inner ℝ (L u) (K u)=0:=hL.2.2.2.2.2
  have hJL:inner ℝ (J u) (L u)=0:=by rwa [real_inner_comm]
  have hKL:inner ℝ (K u) (L u)=0:=by rwa [real_inner_comm]
  have hMJ:inner ℝ (M u) (J u)=0:=by
    change inner ℝ (R u-(b • J u+c • K u+d • L u)) (J u)=0
    rw [inner_sub_left,inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_smul_left,hJu,hKJ,hLJ]
    simp [b]
  have hMK:inner ℝ (M u) (K u)=0:=by
    change inner ℝ (R u-(b • J u+c • K u+d • L u)) (K u)=0
    rw [inner_sub_left,inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_smul_left,hJK,hKu,hLK]
    simp [c]
  have hML:inner ℝ (M u) (L u)=0:=by
    change inner ℝ (R u-(b • J u+c • K u+d • L u)) (L u)=0
    rw [inner_sub_left,inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_smul_left,hJL,hKL,hLu]
    simp [d]
  have hm:=actualLinearCommutant_noFourthImaginary A hA hJ hK hM sJ sK sM u hu hJn hKn hJK hMJ hMK hML
  refine ⟨a,b,c,d,?_⟩
  have he:R=b • J+c • K+d • L:=sub_eq_zero.mp hm
  have h:=sub_eq_iff_eq_add.mp he
  rw [h]
  abel

end
end HomogeneousRanders
