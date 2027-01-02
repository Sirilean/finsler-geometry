import HomogeneousRanders.ActualComplexFrameCoordinates

/-! In an actual complete paired frame, a real orthogonal operator
commuting with the given orthogonal complex structure becomes a
genuine complex-linear unitary matrix, and conversely. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators
variable {n k : ℕ}

theorem actualComplexScalarSplit (a : ℂ) (z : CVector k) :
    a • z=(a.re:ℂ) • z+(a.im:ℂ) • (Complex.I • z) := by
  funext i
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  ring

def actualComplexConjugatedLinear
    (J : Matrix (Fin n) (Fin n) ℝ) (hJ : Skew J) (hJ2 : J*J= -1)
    (e : actualComplexPairFrame J k) (hn : n=2*k)
    (R : Vec (Fin n)→ₗ[ℝ]Vec (Fin n))
    (hRJ : ∀ x,R (ambientAct J x)=ambientAct J (R x)) :
    CVector k→ₗ[ℂ]CVector k where
  toFun z := actualComplexFrameToC J e (R (actualComplexFrameFromC J e z))
  map_add' z w := by rw [actualComplexFrameFromCAdd,map_add,actualComplexFrameToCAdd]
  map_smul' a z := by
    change actualComplexFrameToC J e (R (actualComplexFrameFromC J e (a • z)))=
      a • actualComplexFrameToC J e (R (actualComplexFrameFromC J e z))
    rw [actualComplexScalarSplit a z,actualComplexFrameFromCAdd,
      actualComplexFrameFromCRealSMul,actualComplexFrameFromCRealSMul,
      actualComplexFrameFromCRotation J hJ hJ2 e hn,map_add,map_smul,map_smul,hRJ,
      actualComplexFrameToCAdd,actualComplexFrameToCRealSMul,actualComplexFrameToCRealSMul,
      actualComplexFrameToCRotation J hJ hJ2 e]
    exact (actualComplexScalarSplit a _).symm

def actualComplexLinearMatrix (T : CVector k→ₗ[ℂ]CVector k) :
    Matrix (Fin k) (Fin k) ℂ := fun i j=>T (actualComplexBasis j) i

theorem actualComplexLinearMatrixAction (T : CVector k→ₗ[ℂ]CVector k) (z : CVector k) :
    (actualComplexLinearMatrix T).mulVec z=T z := by
  have h : (∑ j,z j • actualComplexBasis j)=z := by
    funext i
    simp [actualComplexBasis,Finset.sum_ite_eq',Pi.smul_apply,smul_eq_mul,mul_ite]
  have he := congrArg T h
  rw [map_sum] at he
  funext i
  have hh := congrFun he i
  simpa [actualComplexLinearMatrix,Matrix.mulVec,dotProduct,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm] using hh

theorem actualComplexConjugatedIsUnitary
    (J : Matrix (Fin n) (Fin n) ℝ) (hJ : Skew J) (hJ2 : J*J= -1)
    (e : actualComplexPairFrame J k) (hn : n=2*k)
    (R : Vec (Fin n)→ₗ[ℝ]Vec (Fin n))
    (hR : ∀ x y,dot (R x) (R y)=dot x y)
    (hRJ : ∀ x,R (ambientAct J x)=ambientAct J (R x)) :
    ComplexUnitaryMatrix (actualComplexLinearMatrix
      (actualComplexConjugatedLinear J hJ hJ2 e hn R hRJ)) := by
  let T := actualComplexConjugatedLinear J hJ hJ2 e hn R hRJ
  have hs := LinearMap.injective_iff_surjective.mp (navigationLinearDotInjective R hR)
  have hT : Function.Surjective T := by
    intro z
    obtain ⟨x,hx⟩ := hs (actualComplexFrameFromC J e z)
    refine ⟨actualComplexFrameToC J e x,?_⟩
    change actualComplexFrameToC J e (R (actualComplexFrameFromC J e (actualComplexFrameToC J e x)))=z
    rw [actualComplexFrameFromTo J hJ hJ2 e hn,hx,actualComplexFrameToFrom J hJ hJ2 e]
  refine ⟨fun z=>by obtain ⟨w,hw⟩:=hT z;exact ⟨w,(actualComplexLinearMatrixAction T w).trans hw⟩,?_⟩
  intro z w
  simp only [actualComplexLinearMatrixAction]
  have hRe (a b : CVector k) : (cHerm (T a) (T b)).re=(cHerm a b).re := by
    change (cHerm (actualComplexFrameToC J e (R (actualComplexFrameFromC J e a)))
      (actualComplexFrameToC J e (R (actualComplexFrameFromC J e b)))).re=_
    rw [actualComplexFrameToCHermReal J hJ hJ2 e hn,hR,
      actualComplexFrameFromCHermReal J hJ hJ2 e hn]
  apply Complex.ext
  · exact hRe z w
  · have h := hRe z (Complex.I • w)
    rw [map_smul,cHerm_smul_right,cHerm_smul_right] at h
    simpa [Complex.mul_re] using h

def actualComplexMatrixRealification
    (J : Matrix (Fin n) (Fin n) ℝ) (e : actualComplexPairFrame J k)
    (A : Matrix (Fin k) (Fin k) ℂ) (x : Vec (Fin n)) : Vec (Fin n) :=
  actualComplexFrameFromC J e (A.mulVec (actualComplexFrameToC J e x))

theorem actualComplexMatrixRealificationOrthogonal
    (J : Matrix (Fin n) (Fin n) ℝ) (hJ : Skew J) (hJ2 : J*J= -1)
    (e : actualComplexPairFrame J k) (hn : n=2*k)
    (A : Matrix (Fin k) (Fin k) ℂ) (hA : ComplexUnitaryMatrix A)
    (x y : Vec (Fin n)) :
    dot (actualComplexMatrixRealification J e A x) (actualComplexMatrixRealification J e A y)=dot x y := by
  unfold actualComplexMatrixRealification
  rw [actualComplexFrameFromCHermReal J hJ hJ2 e hn,hA.2,
    actualComplexFrameToCHermReal J hJ hJ2 e hn]

theorem actualComplexMatrixRealificationCommutes
    (J : Matrix (Fin n) (Fin n) ℝ) (hJ : Skew J) (hJ2 : J*J= -1)
    (e : actualComplexPairFrame J k) (hn : n=2*k)
    (A : Matrix (Fin k) (Fin k) ℂ) (x : Vec (Fin n)) :
    actualComplexMatrixRealification J e A (ambientAct J x)=
      ambientAct J (actualComplexMatrixRealification J e A x) := by
  unfold actualComplexMatrixRealification
  rw [actualComplexFrameToCRotation J hJ hJ2 e,Matrix.mulVec_smul,
    actualComplexFrameFromCRotation J hJ hJ2 e hn]

theorem actualComplexMatrixRealificationConjugate
    (J : Matrix (Fin n) (Fin n) ℝ) (hJ : Skew J) (hJ2 : J*J= -1)
    (e : actualComplexPairFrame J k) (hn : n=2*k)
    (R : Vec (Fin n)→ₗ[ℝ]Vec (Fin n))
    (hRJ : ∀ x,R (ambientAct J x)=ambientAct J (R x)) (x : Vec (Fin n)) :
    actualComplexMatrixRealification J e
      (actualComplexLinearMatrix (actualComplexConjugatedLinear J hJ hJ2 e hn R hRJ)) x=R x := by
  unfold actualComplexMatrixRealification
  rw [actualComplexLinearMatrixAction]
  change actualComplexFrameFromC J e (actualComplexFrameToC J e
    (R (actualComplexFrameFromC J e (actualComplexFrameToC J e x))))=R x
  rw [actualComplexFrameFromTo J hJ hJ2 e hn,actualComplexFrameFromTo J hJ hJ2 e hn]

end
end HomogeneousRanders
