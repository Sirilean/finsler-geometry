import HomogeneousRanders.ActualOrthogonalComplexFrames

/-! Two actual orthogonal complex structures have paired real
orthonormal frames of the same length, constructed independently.
Analysis in the first frame and synthesis in the second gives
the actual orthogonal intertwiner. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators
variable {n k : ℕ}

theorem actualComplexFrameAnalysisRotation
    (J : Matrix (Fin n) (Fin n) ℝ) (hJ : Skew J) (hJ2 : J*J= -1)
    (e : actualComplexPairFrame J k) (x : Vec (Fin n)) :
    actualComplexFrameAnalysis J e.val (ambientAct J x)=
      (-(actualComplexFrameAnalysis J e.val x).2,(actualComplexFrameAnalysis J e.val x).1) := by
  apply Prod.ext <;> funext i
  · change dot (e.val i) (ambientAct J x)= -dot (ambientAct J (e.val i)) x
    linarith [navigationWindSkewPairing J hJ (e.val i) x]
  · exact actualComplexMatrixDot J hJ hJ2 (e.val i) x

theorem actualComplexFrameSynthesisRotation
    (J : Matrix (Fin n) (Fin n) ℝ) (hJ : Skew J) (hJ2 : J*J= -1)
    (e : actualComplexPairFrame J k) (hn : n=2*k)
    (a : Vec (Fin k)×Vec (Fin k)) :
    actualComplexFrameSynthesis J e.val (-a.2,a.1)=
      ambientAct J (actualComplexFrameSynthesis J e.val a) := by
  apply actualComplexFrameAnalysisInjective J hJ hJ2 e hn
  rw [actualComplexFrameAnalysisRotation J hJ hJ2 e,
    actualComplexFrameAnalysisSynthesis J hJ hJ2 e,actualComplexFrameAnalysisSynthesis J hJ hJ2 e]

theorem actualComplexFrameSynthesisDot
    (J : Matrix (Fin n) (Fin n) ℝ) (hJ : Skew J) (hJ2 : J*J= -1)
    (e : actualComplexPairFrame J k) (hn : n=2*k)
    (a b : Vec (Fin k)×Vec (Fin k)) :
    dot (actualComplexFrameSynthesis J e.val a) (actualComplexFrameSynthesis J e.val b)=
      dot a.1 b.1+dot a.2 b.2 := by
  rw [actualComplexFrameDotAnalysis J hJ hJ2 e hn,
    actualComplexFrameAnalysisSynthesis J hJ hJ2 e,
    actualComplexFrameAnalysisSynthesis J hJ hJ2 e]

def actualLinearMatrix (R : Vec (Fin n)→ₗ[ℝ]Vec (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ := fun i j=>R (localBasis j) i

theorem actualLinearMatrixAction (R : Vec (Fin n)→ₗ[ℝ]Vec (Fin n)) (x : Vec (Fin n)) :
    ambientAct (actualLinearMatrix R) x=R x := by
  have h := congrArg R (basisExpansion x)
  rw [map_sum] at h
  simp only [map_smul] at h
  funext i
  have hi := congrFun h i
  simpa [ambientAct,actualLinearMatrix,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using hi

theorem actualLinearMatrixOrthogonal (R : Vec (Fin n)→ₗ[ℝ]Vec (Fin n))
    (hR : ∀ x y,dot (R x) (R y)=dot x y) : Orthogonal (actualLinearMatrix R) := by
  let U := actualLinearMatrix R
  have hleft : U.transpose*U=1 := by
    ext i j
    change dot (R (localBasis i)) (R (localBasis j))=(1:Matrix (Fin n) (Fin n) ℝ) i j
    rw [hR,actualCoordinateBasisPair]
    simp [Matrix.one_apply]
  have hdet := congrArg Matrix.det hleft
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at hdet
  have hne : U.det≠0 := by intro h;rw [h,mul_zero] at hdet;norm_num at hdet
  have hinv := Matrix.mul_nonsing_inv U (isUnit_iff_ne_zero.mpr hne)
  have htrans : U.transpose=U⁻¹ := by
    calc
      U.transpose=U.transpose*(U*U⁻¹) := by rw [hinv,mul_one]
      _=(U.transpose*U)*U⁻¹ := by rw [mul_assoc]
      _=U⁻¹ := by rw [hleft,one_mul]
  exact ⟨hleft,by rw [htrans,hinv]⟩

theorem actualOrthogonalComplexConjugacy : OrthogonalComplexConjugacyGoal := by
  intro n J K hJ hK hJ2 hK2
  obtain ⟨k,hk⟩ := actualOrthogonalComplexEven n J hJ hJ2
  have hn : n=2*k := by omega
  obtain ⟨e⟩ := actualComplexFrameExists J hJ hJ2 k (by omega)
  obtain ⟨f⟩ := actualComplexFrameExists K hK hK2 k (by omega)
  let R := (actualComplexFrameSynthesis K f.val).comp (actualComplexFrameAnalysis J e.val)
  have hR (x y : Vec (Fin n)) : dot (R x) (R y)=dot x y := by
    change dot (actualComplexFrameSynthesis K f.val (actualComplexFrameAnalysis J e.val x))
      (actualComplexFrameSynthesis K f.val (actualComplexFrameAnalysis J e.val y))=_
    rw [actualComplexFrameSynthesisDot K hK hK2 f hn]
    exact (actualComplexFrameDotAnalysis J hJ hJ2 e hn x y).symm
  have hRJ (x : Vec (Fin n)) : R (ambientAct J x)=ambientAct K (R x) := by
    change actualComplexFrameSynthesis K f.val (actualComplexFrameAnalysis J e.val (ambientAct J x))=
      ambientAct K (actualComplexFrameSynthesis K f.val (actualComplexFrameAnalysis J e.val x))
    rw [actualComplexFrameAnalysisRotation J hJ hJ2 e,
      actualComplexFrameSynthesisRotation K hK hK2 f hn]
  let U := actualLinearMatrix R
  refine ⟨U,actualLinearMatrixOrthogonal R hR,?_⟩
  ext i j
  have h : ambientAct U (ambientAct J (localBasis j))=
      ambientAct K (ambientAct U (localBasis j)) := by
    rw [actualLinearMatrixAction R,actualLinearMatrixAction R]
    exact hRJ (localBasis j)
  change matrixAct U (matrixAct J (localBasis j))=
    matrixAct K (matrixAct U (localBasis j)) at h
  rw [←matrixActMulActual,←matrixActMulActual] at h
  have hi := congrFun h i
  simpa [matrixAct,localBasis,mul_ite] using hi

end
end HomogeneousRanders
