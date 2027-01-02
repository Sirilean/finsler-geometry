import HomogeneousRanders.ActualComplexCentralizerRealification
import HomogeneousRanders.ActualRoundIsometryLinear

/-! Every real orthogonal matrix commuting with an orthogonal
complex structure is in the continuous realification image of
the actual connected unitary matrix group. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Topology
open scoped BigOperators
variable {n k : ℕ}

def actualComplexRealificationLinear
    (J : Matrix (Fin n) (Fin n) ℝ) (e : actualComplexPairFrame J k)
    (A : Matrix (Fin k) (Fin k) ℂ) : Vec (Fin n)→ₗ[ℝ]Vec (Fin n) where
  toFun := actualComplexMatrixRealification J e A
  map_add' x y := by
    unfold actualComplexMatrixRealification
    rw [actualComplexFrameToCAdd,Matrix.mulVec_add,actualComplexFrameFromCAdd]
  map_smul' r x := by
    unfold actualComplexMatrixRealification
    rw [actualComplexFrameToCRealSMul,Matrix.mulVec_smul,actualComplexFrameFromCRealSMul]
    rfl

def actualComplexRealificationMatrix
    (J : Matrix (Fin n) (Fin n) ℝ) (e : actualComplexPairFrame J k)
    (A : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin n) (Fin n) ℝ :=
  actualLinearMatrix (actualComplexRealificationLinear J e A)

theorem actualComplexRealificationMatrixAction
    (J : Matrix (Fin n) (Fin n) ℝ) (e : actualComplexPairFrame J k)
    (A : Matrix (Fin k) (Fin k) ℂ) (x : Vec (Fin n)) :
    ambientAct (actualComplexRealificationMatrix J e A) x=
      actualComplexMatrixRealification J e A x :=
  actualLinearMatrixAction (actualComplexRealificationLinear J e A) x

theorem actualComplexRealificationMatrixContinuous
    (J : Matrix (Fin n) (Fin n) ℝ) (e : actualComplexPairFrame J k) :
    Continuous (actualComplexRealificationMatrix J e) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun A=>actualComplexMatrixRealification J e A (localBasis j) i)
  unfold actualComplexMatrixRealification actualComplexFrameFromC
  have hA : Continuous (fun A : Matrix (Fin k) (Fin k) ℂ=>
      A.mulVec (actualComplexFrameToC J e (localBasis j))) := by
    apply continuous_pi
    intro i
    unfold Matrix.mulVec
    fun_prop
  have hPair : Continuous (fun A : Matrix (Fin k) (Fin k) ℂ=>
      ((fun i=>(A.mulVec (actualComplexFrameToC J e (localBasis j)) i).re),
       (fun i=>(A.mulVec (actualComplexFrameToC J e (localBasis j)) i).im))) := by
    apply Continuous.prodMk
    · exact continuous_pi (fun i=>Complex.continuous_re.comp ((continuous_apply i).comp hA))
    · exact continuous_pi (fun i=>Complex.continuous_im.comp ((continuous_apply i).comp hA))
  exact (continuous_apply i).comp ((actualComplexFrameSynthesis J e.val).toContinuousLinearMap.continuous.comp hPair)

def actualOrthogonalComplexCentralizerSet (J : Matrix (Fin n) (Fin n) ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  {U|Orthogonal U ∧ U*J=J*U}

theorem actualComplexRealificationImage
    (J : Matrix (Fin n) (Fin n) ℝ) (hJ : Skew J) (hJ2 : J*J= -1)
    (e : actualComplexPairFrame J k) (hn : n=2*k) :
    actualComplexRealificationMatrix J e '' actualUnitaryMatrixSet k=
      actualOrthogonalComplexCentralizerSet J := by
  ext U
  constructor
  · rintro ⟨A,hA,rfl⟩
    have hR := actualComplexMatrixRealificationOrthogonal J hJ hJ2 e hn A hA
    have hC := actualComplexMatrixRealificationCommutes J hJ hJ2 e hn A
    refine ⟨actualLinearMatrixOrthogonal (actualComplexRealificationLinear J e A) hR,?_⟩
    ext i j
    have h := congrFun (hC (localBasis j)) i
    rw [←actualComplexRealificationMatrixAction,←actualComplexRealificationMatrixAction] at h
    change matrixAct (actualComplexRealificationMatrix J e A) (matrixAct J (localBasis j)) i=
      matrixAct J (matrixAct (actualComplexRealificationMatrix J e A) (localBasis j)) i at h
    rw [←matrixActMulActual,←matrixActMulActual] at h
    simpa [matrixAct,localBasis,mul_ite] using h
  · rintro ⟨hU,hC⟩
    let R := navigationWindLinear U
    have hR : ∀ x y,dot (R x) (R y)=dot x y := actualOrthogonalMatrixDot U hU
    have hRJ : ∀ x,R (ambientAct J x)=ambientAct J (R x) := by
      intro x
      change matrixAct U (matrixAct J x)=matrixAct J (matrixAct U x)
      rw [←matrixActMulActual,←matrixActMulActual,hC]
    let A := actualComplexLinearMatrix (actualComplexConjugatedLinear J hJ hJ2 e hn R hRJ)
    have hA := actualComplexConjugatedIsUnitary J hJ hJ2 e hn R hR hRJ
    refine ⟨A,hA,?_⟩
    ext i j
    have h := congrFun (actualComplexMatrixRealificationConjugate J hJ hJ2 e hn R hRJ (localBasis j)) i
    change actualComplexRealificationMatrix J e A i j=matrixAct U (localBasis j) i at h
    simpa [matrixAct,localBasis,mul_ite] using h

theorem actualOrthogonalComplexCentralizerPathConnected
    (J : Matrix (Fin n) (Fin n) ℝ) (hJ : Skew J) (hJ2 : J*J= -1) :
    IsPathConnected (actualOrthogonalComplexCentralizerSet J) := by
  obtain ⟨k,hEq⟩ := actualOrthogonalComplexEven n J hJ hJ2
  have hn : n=2*k := by omega
  obtain ⟨e⟩ := actualComplexFrameExists J hJ hJ2 k (by omega)
  rw [←actualComplexRealificationImage J hJ hJ2 e hn]
  exact (actualUnitaryMatrixPathConnected k).image
    (actualComplexRealificationMatrixContinuous J e)

end
end HomogeneousRanders
