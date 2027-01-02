import HomogeneousRanders.ActualUnitaryPathConnected
import HomogeneousRanders.ActualOrthogonalComplexConjugacy

/-! Coordinate identification of a genuine orthogonal complex
structure: the already constructed orthonormal paired real frame
is the realification of actual complex coordinates. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators
variable {n k : ℕ}

def actualComplexFrameToC (J : Matrix (Fin n) (Fin n) ℝ)
    (e : actualComplexPairFrame J k) (x : Vec (Fin n)) : CVector k :=
  fun i=>⟨(actualComplexFrameAnalysis J e.val x).1 i,
    (actualComplexFrameAnalysis J e.val x).2 i⟩

def actualComplexFrameFromC (J : Matrix (Fin n) (Fin n) ℝ)
    (e : actualComplexPairFrame J k) (z : CVector k) : Vec (Fin n) :=
  actualComplexFrameSynthesis J e.val (fun i=>(z i).re,fun i=>(z i).im)

theorem actualComplexFrameToFrom (J : Matrix (Fin n) (Fin n) ℝ)
    (hJ : Skew J) (hJ2 : J*J= -1) (e : actualComplexPairFrame J k) (z : CVector k) :
    actualComplexFrameToC J e (actualComplexFrameFromC J e z)=z := by
  funext i
  unfold actualComplexFrameToC actualComplexFrameFromC
  rw [actualComplexFrameAnalysisSynthesis J hJ hJ2 e]

theorem actualComplexFrameFromTo (J : Matrix (Fin n) (Fin n) ℝ)
    (hJ : Skew J) (hJ2 : J*J= -1) (e : actualComplexPairFrame J k)
    (hn : n=2*k) (x : Vec (Fin n)) :
    actualComplexFrameFromC J e (actualComplexFrameToC J e x)=x :=
  actualComplexFrameSynthesisAnalysis J hJ hJ2 e hn x

theorem actualComplexFrameToCAdd (J : Matrix (Fin n) (Fin n) ℝ)
    (e : actualComplexPairFrame J k) (x y : Vec (Fin n)) :
    actualComplexFrameToC J e (x+y)=actualComplexFrameToC J e x+actualComplexFrameToC J e y := by
  funext i
  apply Complex.ext <;> simp [actualComplexFrameToC,map_add]

theorem actualComplexFrameToCRealSMul (J : Matrix (Fin n) (Fin n) ℝ)
    (e : actualComplexPairFrame J k) (r : ℝ) (x : Vec (Fin n)) :
    actualComplexFrameToC J e (r • x)=(r:ℂ) • actualComplexFrameToC J e x := by
  funext i
  apply Complex.ext <;> simp [actualComplexFrameToC,map_smul,Complex.mul_re,Complex.mul_im]

theorem actualComplexFrameToCRotation (J : Matrix (Fin n) (Fin n) ℝ)
    (hJ : Skew J) (hJ2 : J*J= -1) (e : actualComplexPairFrame J k) (x : Vec (Fin n)) :
    actualComplexFrameToC J e (ambientAct J x)=Complex.I • actualComplexFrameToC J e x := by
  funext i
  unfold actualComplexFrameToC
  rw [actualComplexFrameAnalysisRotation J hJ hJ2 e]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

theorem actualComplexFrameFromCAdd (J : Matrix (Fin n) (Fin n) ℝ)
    (e : actualComplexPairFrame J k) (z w : CVector k) :
    actualComplexFrameFromC J e (z+w)=actualComplexFrameFromC J e z+actualComplexFrameFromC J e w := by
  unfold actualComplexFrameFromC
  rw [←map_add]
  rfl

theorem actualComplexFrameFromCRealSMul (J : Matrix (Fin n) (Fin n) ℝ)
    (e : actualComplexPairFrame J k) (r : ℝ) (z : CVector k) :
    actualComplexFrameFromC J e ((r:ℂ) • z)=r • actualComplexFrameFromC J e z := by
  unfold actualComplexFrameFromC
  rw [←map_smul]
  congr 1
  apply Prod.ext <;> funext i <;> simp [Complex.mul_re,Complex.mul_im]

theorem actualComplexFrameFromCRotation (J : Matrix (Fin n) (Fin n) ℝ)
    (hJ : Skew J) (hJ2 : J*J= -1) (e : actualComplexPairFrame J k)
    (hn : n=2*k) (z : CVector k) :
    actualComplexFrameFromC J e (Complex.I • z)=ambientAct J (actualComplexFrameFromC J e z) := by
  unfold actualComplexFrameFromC
  rw [←actualComplexFrameSynthesisRotation J hJ hJ2 e hn]
  congr 1
  apply Prod.ext <;> funext i <;> simp [Complex.mul_re,Complex.mul_im]

theorem actualComplexFrameToCHermReal (J : Matrix (Fin n) (Fin n) ℝ)
    (hJ : Skew J) (hJ2 : J*J= -1) (e : actualComplexPairFrame J k)
    (hn : n=2*k) (x y : Vec (Fin n)) :
    (cHerm (actualComplexFrameToC J e x) (actualComplexFrameToC J e y)).re=dot x y := by
  rw [actualComplexFrameDotAnalysis J hJ hJ2 e hn x y]
  unfold cHerm actualComplexFrameToC dot
  rw [Complex.re_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Complex.mul_re]

theorem actualComplexFrameFromCHermReal (J : Matrix (Fin n) (Fin n) ℝ)
    (hJ : Skew J) (hJ2 : J*J= -1) (e : actualComplexPairFrame J k)
    (hn : n=2*k) (z w : CVector k) :
    dot (actualComplexFrameFromC J e z) (actualComplexFrameFromC J e w)=(cHerm z w).re := by
  rw [←actualComplexFrameToCHermReal J hJ hJ2 e hn,
    actualComplexFrameToFrom J hJ hJ2 e,actualComplexFrameToFrom J hJ hJ2 e]

end
end HomogeneousRanders
