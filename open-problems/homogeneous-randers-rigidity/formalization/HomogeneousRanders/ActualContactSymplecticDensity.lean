import HomogeneousRanders.ActualCanonicalContactForm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Actual coordinate symplectic density of the Hilbert momentum
form on the slit tangent chart. The determinant identity is
constructive for every dimension, obtained by exact block
factorization of the literal derivative, not a Pfaffian oracle.
Global measure gluing is a separate downstream step. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators

abbrev PhaseIndex (n : ℕ) := Fin n ⊕ Fin n

def chartLegendreJacobianMatrix {n : ℕ} (L : LocalL n) (q v : Vec (Fin n)) :
    Matrix (PhaseIndex n) (PhaseIndex n) ℝ :=
  Matrix.fromBlocks (1:Matrix (Fin n) (Fin n) ℝ) 0 (mixedXY L q v) (gMatrix L q v)

def canonicalPhaseTwoMatrix (n : ℕ) : Matrix (PhaseIndex n) (PhaseIndex n) ℝ :=
  Matrix.fromBlocks (0:Matrix (Fin n) (Fin n) ℝ) (-1) 1 0

def chartContactTwoMatrix {n : ℕ} (L : LocalL n) (q v : Vec (Fin n)) :
    Matrix (PhaseIndex n) (PhaseIndex n) ℝ :=
  let M : Matrix (Fin n) (Fin n) ℝ := mixedXY L q v
  let G := gMatrix L q v
  Matrix.fromBlocks (M.transpose-M) (-G) G.transpose 0

theorem chartContactTwoMatrixFactorization {n : ℕ}
    (L : LocalL n) (q v : Vec (Fin n)) :
    chartContactTwoMatrix L q v =
      (chartLegendreJacobianMatrix L q v).transpose *
        canonicalPhaseTwoMatrix n * chartLegendreJacobianMatrix L q v := by
  unfold chartContactTwoMatrix chartLegendreJacobianMatrix canonicalPhaseTwoMatrix
  rw [Matrix.fromBlocks_transpose,Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply]
  simp [sub_eq_add_neg,add_comm]

theorem canonicalPhaseMatrixOrthogonal (n : ℕ) :
    (canonicalPhaseTwoMatrix n).transpose*canonicalPhaseTwoMatrix n=1 := by
  unfold canonicalPhaseTwoMatrix
  rw [Matrix.fromBlocks_transpose,Matrix.fromBlocks_multiply]
  simp

theorem canonicalPhaseMatrixDetAbs (n : ℕ) :
    |Matrix.det (canonicalPhaseTwoMatrix n)|=1 := by
  have h := congrArg Matrix.det (canonicalPhaseMatrixOrthogonal n)
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at h
  have hs : |Matrix.det (canonicalPhaseTwoMatrix n)|^2=1 := by
    rw [sq_abs,pow_two,h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show |Matrix.det (canonicalPhaseTwoMatrix n)|^2=(1:ℝ)^2 by simpa using hs) with he|he
  · exact he
  · linarith [abs_nonneg (Matrix.det (canonicalPhaseTwoMatrix n))]

theorem chartLegendreJacobianDet {n : ℕ} (L : LocalL n) (q v : Vec (Fin n)) :
    Matrix.det (chartLegendreJacobianMatrix L q v)=Matrix.det (gMatrix L q v) := by
  unfold chartLegendreJacobianMatrix
  rw [Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul]

theorem chartContactTwoMatrixDetAbs {n : ℕ} (L : LocalL n) (q v : Vec (Fin n)) :
    |Matrix.det (chartContactTwoMatrix L q v)|=(Matrix.det (gMatrix L q v))^2 := by
  rw [chartContactTwoMatrixFactorization,Matrix.det_mul,Matrix.det_mul,
    Matrix.det_transpose,chartLegendreJacobianDet,abs_mul,abs_mul,
    canonicalPhaseMatrixDetAbs,mul_one,←pow_two,sq_abs]

/-- A genuine chart transition or flow Jacobian preserving this
actual two-form transforms the scalar positive density by its
ordinary absolute determinant. This is the local algebra entering
change of variables; the two-form equality must be derived for
the actual maps, not assumed in the global measure theorem. -/
theorem actualSymplecticDensityChange {n : ℕ} (L M : LocalL n)
    (q v r w : Vec (Fin n)) (A : Matrix (PhaseIndex n) (PhaseIndex n) ℝ)
    (hA : A.transpose*chartContactTwoMatrix M r w*A=chartContactTwoMatrix L q v) :
    |Matrix.det A| *|Matrix.det (gMatrix M r w)|=|Matrix.det (gMatrix L q v)| := by
  have h := congrArg (fun B : Matrix (PhaseIndex n) (PhaseIndex n) ℝ=>|B.det|) hA
  simp only [Matrix.det_mul,Matrix.det_transpose,abs_mul,chartContactTwoMatrixDetAbs] at h
  have hs : (|Matrix.det A| *|Matrix.det (gMatrix M r w)|)^2=
      |Matrix.det (gMatrix L q v)|^2 := by
    rw [mul_pow,pow_two |Matrix.det A|,sq_abs,sq_abs]
    linear_combination h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
  · exact h
  · have h0 := mul_nonneg (abs_nonneg (Matrix.det A))
        (abs_nonneg (Matrix.det (gMatrix M r w)))
    have h1 := abs_nonneg (Matrix.det (gMatrix L q v))
    linarith

end
end HomogeneousRanders
