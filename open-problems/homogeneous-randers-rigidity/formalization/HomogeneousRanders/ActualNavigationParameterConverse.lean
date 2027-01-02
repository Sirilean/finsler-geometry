import HomogeneousRanders.ActualNavigationParameterUnique
import HomogeneousRanders.ActualUnitaryCentralizerIsomorphism
import HomogeneousRanders.ActualNonzeroWindCW

/-! Complete the parameter classification by exhibiting an actual
sphere isometry for two normalized navigation metrics of equal
wind speed, and obtain the even-dimensional zero-wind assertion. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem actualZeroWindMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ConstantLength A 0) : A=0 := by
  ext i j
  have h := navigationWindLengthPairing A 0 hA (localBasis j) (localBasis j)
  have h0 : dot (ambientAct A (localBasis j)) (ambientAct A (localBasis j))=0 := by simpa using h
  have he := roundDotSelfZero _ h0
  have hi := congrFun he i
  change matrixAct A (localBasis j) i=0 at hi
  simpa [matrixAct,localBasis,mul_ite] using hi

theorem actualEqualWindSpeedConjugacy {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ) (b : ℝ)
    (hA : Skew A) (hB : Skew B) (hAl : ConstantLength A b) (hBl : ConstantLength B b)
    (hb : 0≤b) : ∃ U : Matrix (Fin n) (Fin n) ℝ,Orthogonal U ∧ U*A=B*U := by
  by_cases h0 : b=0
  · subst b
    rw [actualZeroWindMatrix A hAl,actualZeroWindMatrix B hBl]
    exact ⟨1,⟨by simp,by simp⟩,by simp⟩
  have hp : 0<b := lt_of_le_of_ne hb (Ne.symm h0)
  cases n
  · exact ⟨1,⟨by simp,by simp⟩,Subsingleton.elim _ _⟩
  rename_i n
  let J := b⁻¹ • A
  let K := b⁻¹ • B
  obtain ⟨hJ,hJJ⟩ := actualWindComplexMatrix A b hA hAl hp
  obtain ⟨hK,hKK⟩ := actualWindComplexMatrix B b hB hBl hp
  obtain ⟨U,hU,hC⟩ := actualOrthogonalComplexConjugacy (n+1) J K hJ hK hJJ hKK
  refine ⟨U,hU,?_⟩
  change U*(b⁻¹ • A)=(b⁻¹ • B)*U at hC
  rw [Matrix.mul_smul,Matrix.smul_mul] at hC
  exact smul_right_injective _ (inv_ne_zero h0) hC

theorem actualNavigationSameSpeedIsometric {n : ℕ}
    (F G : SphereMetric (Fin (n+1))) (A B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (b : ℝ) (hA : Skew A) (hB : Skew B) (hAl : ConstantLength A b) (hBl : ConstantLength B b)
    (hb : 0≤b) (hb1 : b<1) (hFA : NavigationSupport F.F A) (hGB : NavigationSupport G.F B) :
    ∃ D : SphereDiffeomorphism (Fin (n+1)),ActualMetricIsometryBetween F G D := by
  obtain ⟨U,hU,hComm⟩ := actualEqualWindSpeedConjugacy A B b hA hB hAl hBl hb
  let R := navigationWindLinear U
  have hR : ∀ x y,dot (R x) (R y)=dot x y := actualOrthogonalMatrixDot U hU
  let D := navigationLinearDiffeomorphism R hR
  refine ⟨D,?_⟩
  intro x y hx hy
  have hRx : OnSphere (R x) := by unfold OnSphere; rwa [hR]
  have hRy : Tangent (R x) (R y) := by unfold Tangent; rwa [hR]
  have hC : ambientAct B (R x)=R (ambientAct A x) := by
    change matrixAct B (matrixAct U x)=matrixAct U (matrixAct A x)
    rw [←matrixActMulActual,←matrixActMulActual,hComm]
  have hAw : dot (ambientAct A x) (ambientAct A x)<1 := by
    rw [navigationWindLengthPairing A b hAl,show dot x x=1 from hx,mul_one]
    have he : b^2≤b := by nlinarith [mul_nonneg hb (sub_nonneg.mpr hb1.le)]
    exact he.trans_lt hb1
  have hBw : dot (ambientAct B (R x)) (ambientAct B (R x))<1 := by rwa [hC,hR]
  have hD : D.f=R := rfl
  have hDf : fderiv ℝ (R:Vec (Fin (n+1))→Vec (Fin (n+1))) x=R.toContinuousLinearMap :=
    R.toContinuousLinearMap.hasFDerivAt.fderiv
  change G.F (D.f x) (fderiv ℝ D.f x y)=F.F x y
  rw [hD,hDf]
  change G.F (R x) (R y)=F.F x y
  rw [actualNavigationRandersNorm G (R x) (ambientAct B (R x)) hRx
    (actualNavigationWindTangent B hB (R x)) hBw (fun p hp=>hGB _ p hRx hp) (R y) hRy,
    actualNavigationRandersNorm F x (ambientAct A x) hx
    (actualNavigationWindTangent A hA x) hAw (fun p hp=>hFA _ p hx hp) y hy,hC]
  simp only [hR]

theorem actualNavigationEvenSphereWindZero {n : ℕ}
    (hn : Even n) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (b : ℝ)
    (hA : Skew A) (hAl : ConstantLength A b) (hb : 0≤b) : b=0 := by
  by_contra h0
  have hp : 0<b := lt_of_le_of_ne hb (Ne.symm h0)
  obtain ⟨hJ,hJJ⟩ := actualWindComplexMatrix A b hA hAl hp
  have he := actualOrthogonalComplexEven (n+1) (b⁻¹ • A) hJ hJJ
  obtain ⟨a,ha⟩ := hn
  obtain ⟨c,hc⟩ := he
  omega

theorem actualSupportOnTangentCongr {ι : Type*} [Fintype ι]
    (F G : Vec ι→Vec ι→ℝ) (x p : Vec ι)
    (h : ∀ y,Tangent x y→F x y=G x y) : support F x p=support G x p := by
  unfold support
  congr 1
  ext z
  constructor
  · rintro ⟨y,hy,hFy,hz⟩
    exact ⟨y,hy,by rwa [←h y hy],hz⟩
  · rintro ⟨y,hy,hGy,hz⟩
    exact ⟨y,hy,by rwa [h y hy],hz⟩

theorem actualNavigationIsometryIffSameSpeed {n : ℕ} (hn : 1<n)
    (F G : SphereMetric (Fin (n+1))) (A B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (b d : ℝ) (hA : Skew A) (hB : Skew B) (hAl : ConstantLength A b) (hBl : ConstantLength B d)
    (hb : 0≤b) (hb1 : b<1) (hd : 0≤d) (hd1 : d<1)
    (hFA : NavigationSupport F.F A) (hGB : NavigationSupport G.F B) :
    (∃ D : SphereDiffeomorphism (Fin (n+1)),ActualMetricIsometryBetween F G D) ↔ b=d := by
  constructor
  · rintro ⟨D,hD⟩
    have hSD : NavigationSupport (pullbackNorm G D) A := by
      intro x p hx hp
      rw [actualSupportOnTangentCongr _ F.F x p (fun y hy=>hD x y hx hy)]
      exact hFA x p hx hp
    have hSI : NavigationSupport (pullbackNorm G sphereIdentityDiffeomorphism) B := by
      intro x p hx hp
      rw [actualSupportOnTangentCongr _ G.F x p (fun y hy=>sphereIdentityIsometry G x y hx hy)]
      exact hGB x p hx hp
    exact actualNavigationParameterUnique n hn G D sphereIdentityDiffeomorphism A B b d
      hA hAl hb hb1 hB hBl hd hd1 hSD hSI
  · intro he
    subst d
    exact actualNavigationSameSpeedIsometric F G A B b hA hB hAl hBl hb hb1 hFA hGB

end
end HomogeneousRanders
