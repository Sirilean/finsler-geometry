import HomogeneousRanders.ActualNavigationIsometryIdentityComponent

/-! Exact multiplication and inverse coordinates for the realified
unitary matrix group. The identification with the centralizer is
not just equality of sets or a dimension calculation. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Topology
variable {n k : ℕ}

theorem actualComplexRealificationMul
    (J : Matrix (Fin n) (Fin n) ℝ) (hJ : Skew J) (hJ2 : J*J= -1)
    (e : actualComplexPairFrame J k)
    (A B : Matrix (Fin k) (Fin k) ℂ) :
    actualComplexRealificationMatrix J e (A*B)=
      actualComplexRealificationMatrix J e A*actualComplexRealificationMatrix J e B := by
  have ha (x : Vec (Fin n)) : ambientAct (actualComplexRealificationMatrix J e (A*B)) x=
      ambientAct (actualComplexRealificationMatrix J e A)
        (ambientAct (actualComplexRealificationMatrix J e B) x) := by
    simp only [actualComplexRealificationMatrixAction]
    unfold actualComplexMatrixRealification
    rw [actualComplexFrameToFrom J hJ hJ2 e,Matrix.mulVec_mulVec]
  ext i j
  have h := congrFun (ha (localBasis j)) i
  change matrixAct (actualComplexRealificationMatrix J e (A*B)) (localBasis j) i=
    matrixAct (actualComplexRealificationMatrix J e A)
      (matrixAct (actualComplexRealificationMatrix J e B) (localBasis j)) i at h
  rw [←matrixActMulActual] at h
  simpa [matrixAct,localBasis,mul_ite] using h

def actualComplexRealificationReadback
    (J : Matrix (Fin n) (Fin n) ℝ) (e : actualComplexPairFrame J k)
    (U : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j=>actualComplexFrameToC J e (ambientAct U (actualComplexFrameFromC J e (actualComplexBasis j))) i

theorem actualComplexRealificationReadbackLeftInverse
    (J : Matrix (Fin n) (Fin n) ℝ) (hJ : Skew J) (hJ2 : J*J= -1)
    (e : actualComplexPairFrame J k) :
    Function.LeftInverse (actualComplexRealificationReadback J e)
      (actualComplexRealificationMatrix J e) := by
  intro A
  ext i j
  change actualComplexFrameToC J e
    (ambientAct (actualComplexRealificationMatrix J e A)
      (actualComplexFrameFromC J e (actualComplexBasis j))) i=A i j
  rw [actualComplexRealificationMatrixAction]
  unfold actualComplexMatrixRealification
  rw [actualComplexFrameToFrom J hJ hJ2 e,actualComplexFrameToFrom J hJ hJ2 e]
  simp [Matrix.mulVec,dotProduct,actualComplexBasis,mul_ite]

theorem actualComplexRealificationReadbackContinuous
    (J : Matrix (Fin n) (Fin n) ℝ) (e : actualComplexPairFrame J k) :
    Continuous (actualComplexRealificationReadback J e) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have h : Continuous (fun U : Matrix (Fin n) (Fin n) ℝ=>
      ambientAct U (actualComplexFrameFromC J e (actualComplexBasis j))) := by
    apply continuous_pi
    intro p
    change Continuous (fun U : Matrix (Fin n) (Fin n) ℝ=>
      ∑ q,U p q*actualComplexFrameFromC J e (actualComplexBasis j) q)
    fun_prop
  unfold actualComplexRealificationReadback actualComplexFrameToC
  have hA := ((actualComplexFrameAnalysis J e.val).continuous_of_finiteDimensional).comp h
  simp only [Complex.mk_eq_add_mul_I]
  exact (Complex.continuous_ofReal.comp ((continuous_apply i).comp hA.fst)).add
    ((Complex.continuous_ofReal.comp ((continuous_apply i).comp hA.snd)).mul continuous_const)

def actualUnitaryRealCentralizerHomeomorph
    (J : Matrix (Fin n) (Fin n) ℝ) (hJ : Skew J) (hJ2 : J*J= -1)
    (e : actualComplexPairFrame J k) (hn : n=2*k) :
    actualUnitaryMatrixSet k ≃ₜ actualOrthogonalComplexCentralizerSet J := by
  let f := actualComplexRealificationMatrix J e
  let g := actualComplexRealificationReadback J e
  have hL := actualComplexRealificationReadbackLeftInverse J hJ hJ2 e
  change ∀ A, g (f A) = A at hL
  have hIm := actualComplexRealificationImage J hJ hJ2 e hn
  have hf : ∀ A∈actualUnitaryMatrixSet k,f A∈actualOrthogonalComplexCentralizerSet J := by
    intro A hA
    rw [←hIm]
    exact ⟨A,hA,rfl⟩
  have hg : ∀ U∈actualOrthogonalComplexCentralizerSet J,g U∈actualUnitaryMatrixSet k := by
    intro U hU
    rw [←hIm] at hU
    obtain ⟨A,hA,he⟩ := hU
    change f A=U at he
    rw [←he,hL A]
    exact hA
  refine ⟨⟨fun A=>⟨f A.val,hf A.val A.property⟩,fun U=>⟨g U.val,hg U.val U.property⟩,?_,?_⟩,?_,?_⟩
  · intro A;exact Subtype.ext (hL A.val)
  · intro U
    apply Subtype.ext
    have h : U.val ∈ f '' actualUnitaryMatrixSet k := hIm.symm ▸ U.property
    obtain ⟨A,hA,he⟩ := h
    change f A=U.val at he
    change f (g U.val)=U.val
    rw [←he,hL A]
  · exact ((actualComplexRealificationMatrixContinuous J e).comp continuous_subtype_val).subtype_mk _
  · exact ((actualComplexRealificationReadbackContinuous J e).comp continuous_subtype_val).subtype_mk _

end
end HomogeneousRanders
