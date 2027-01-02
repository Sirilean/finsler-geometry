import HomogeneousRanders.LocalODE

/-!
# Derivative of metric pairing along a canonical connection

The product rule for the actual finite matrix pairing gives
d g(J,K)=g(DJ,K)+g(J,DK) when G'=NᵀG+GN.
The metric compatibility identity was derived from the genuine
canonical spray in the preceding modules.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators

theorem dotTransposeAction {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u w : Vec (Fin n)) :
    dot (matrixAct A u) w=dot u (matrixAct A.transpose w) := by
  unfold dot matrixAct
  simp only [Finset.sum_mul,Finset.mul_sum,Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem bilinearMatrixAdd {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (u w : Vec (Fin n)) :
    bilinear (A+B) u w=bilinear A u w+bilinear B u w := by
  simp [bilinear,Matrix.add_apply,add_mul,Finset.sum_add_distrib]

theorem metricCompatibilityPairing {n : ℕ}
    (G N : Matrix (Fin n) (Fin n) ℝ) (u w : Vec (Fin n)) :
    bilinear (N.transpose*G+G*N) u w=
      bilinear G (matrixAct N u) w+bilinear G u (matrixAct N w) := by
  rw [bilinearMatrixAdd]
  simp only [bilinearMatrixPairing, matrixActMulActual]
  rw [←dotTransposeAction N u (matrixAct G w)]

theorem bilinearCurveDerivative {n : ℕ}
    (G : ℝ → Matrix (Fin n) (Fin n) ℝ) (u w : ℝ → Vec (Fin n))
    (t : ℝ) (Gd : Matrix (Fin n) (Fin n) ℝ) (ud wd : Vec (Fin n))
    (hG : ∀ i j, HasDerivAt (fun r => G r i j) (Gd i j) t)
    (hu : HasDerivAt u ud t) (hw : HasDerivAt w wd t) :
    HasDerivAt (fun r => bilinear (G r) (u r) (w r))
      (bilinear Gd (u t) (w t)+bilinear (G t) ud (w t)+
      bilinear (G t) (u t) wd) t := by
  have hui : ∀ i, HasDerivAt (fun r => u r i) (ud i) t :=
    fun i => (ContinuousLinearMap.proj i : Vec (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hu
  have hwi : ∀ j, HasDerivAt (fun r => w r j) (wd j) t :=
    fun j => (ContinuousLinearMap.proj j : Vec (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hw
  have hsum := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => ((hG i j).mul (hui i)).mul (hwi j)))
  convert hsum using 1
  unfold bilinear
  simp only [Pi.mul_apply,add_mul,Finset.sum_add_distrib]

theorem covariantMetricDerivative {n : ℕ}
    (G : ℝ → Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (u w : ℝ → Vec (Fin n)) (t : ℝ) (ud wd : Vec (Fin n))
    (hG : ∀ i j, HasDerivAt (fun r => G r i j)
      ((N.transpose*G t+G t*N) i j) t)
    (hu : HasDerivAt u ud t) (hw : HasDerivAt w wd t) :
    HasDerivAt (fun r => bilinear (G r) (u r) (w r))
      (bilinear (G t) (ud+matrixAct N (u t)) (w t)+
        bilinear (G t) (u t) (wd+matrixAct N (w t))) t := by
  have h := bilinearCurveDerivative G u w t _ ud wd hG hu hw
  rw [metricCompatibilityPairing] at h
  rw [bilinearAddFirst,bilinearAddSecond]
  convert h using 1; ring

theorem parallelMetricDerivativeZero {n : ℕ}
    (G : ℝ → Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (u w : ℝ → Vec (Fin n)) (t : ℝ)
    (hG : ∀ i j, HasDerivAt (fun r => G r i j)
      ((N.transpose*G t+G t*N) i j) t)
    (hu : HasDerivAt u (-matrixAct N (u t)) t)
    (hw : HasDerivAt w (-matrixAct N (w t)) t) :
    HasDerivAt (fun r => bilinear (G r) (u r) (w r)) 0 t := by
  have h := covariantMetricDerivative G N u w t _ _ hG hu hw
  simpa [bilinear] using h

end
end HomogeneousRanders
