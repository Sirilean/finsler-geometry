import HomogeneousRanders.ActualNormalParallelFrame
import HomogeneousRanders.ActualRicciUnitChartInvariant

/-! Exact real trace in a positive canonical metric orthonormal
frame, including the radial vector. This registers the sum of
the genuine normal curvature quadratic values with the raw
Ricci trace, not with a separately assigned scalar. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators

def actualFrameSynthesisMatrix {n : ℕ} (e : Fin n→Vec (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ:=fun i j=>e j i

theorem actualFrameGramMatrix {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (e : Fin n→Vec (Fin n))
    (h : ∀ i j,bilinear G (e i) (e j)=if i=j then 1 else 0) :
    let S := actualFrameSynthesisMatrix e
    S.transpose*G*S=1 := by
  ext i j
  have hh := h i j
  unfold bilinear at hh
  change (∑ l,(∑ k,e i k*G k l)*e j l)=_
  rw [Matrix.one_apply,←hh,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem actualFrameGramInverse {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (e : Fin n→Vec (Fin n))
    (h : ∀ i j,bilinear G (e i) (e j)=if i=j then 1 else 0) :
    let S := actualFrameSynthesisMatrix e
    S*(S.transpose*G)=1 := by
  let S := actualFrameSynthesisMatrix e
  have hGram := actualFrameGramMatrix G e h
  change S.transpose*G*S=1 at hGram
  have hdet := congrArg Matrix.det hGram
  rw [Matrix.det_mul,Matrix.det_one] at hdet
  have hS : S.det≠0 := by intro hh;rw [hh,mul_zero] at hdet;norm_num at hdet
  have hI : S*S⁻¹=1 := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS)
  have he : S.transpose*G=S⁻¹ := by
    calc
      _=(S.transpose*G)*(S*S⁻¹) := by rw [hI,Matrix.mul_one]
      _=(S.transpose*G*S)*S⁻¹ := by simp only [Matrix.mul_assoc]
      _=_ := by rw [hGram,Matrix.one_mul]
  change S*(S.transpose*G)=1
  rw [he,hI]

theorem actualFrameSynthesisReconstruction {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (e : Fin n→Vec (Fin n))
    (h : ∀ i j,bilinear G (e i) (e j)=if i=j then 1 else 0)
    (u : Vec (Fin n)) :
    (∑ i,bilinear G (e i) u • e i)=u := by
  let S := actualFrameSynthesisMatrix e
  have hInv := actualFrameGramInverse G e h
  change S*(S.transpose*G)=1 at hInv
  have hu : matrixAct (S.transpose*G) u=(fun i=>bilinear G (e i) u) := by
    funext i
    unfold matrixAct bilinear S actualFrameSynthesisMatrix
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hS : matrixAct S (fun i=>bilinear G (e i) u)=∑ i,bilinear G (e i) u • e i := by
    funext j
    simp [matrixAct,S,actualFrameSynthesisMatrix,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [←hS,←hu,←matrixActMulActual,hInv,matrixActOne]

theorem actualCurvatureTraceInFrame {n : ℕ} (G R : Matrix (Fin n) (Fin n) ℝ)
    (e : Fin n→Vec (Fin n))
    (h : ∀ i j,bilinear G (e i) (e j)=if i=j then 1 else 0) :
    (∑ i,bilinear G (e i) (matrixAct R (e i)))=∑ i,R i i := by
  let S := actualFrameSynthesisMatrix e
  have hInv := actualFrameGramInverse G e h
  change S*(S.transpose*G)=1 at hInv
  have he : ∀ i,bilinear G (e i) (matrixAct R (e i))=(S.transpose*G*(R*S)) i i := by
    intro i
    unfold bilinear matrixAct S actualFrameSynthesisMatrix
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l hl
    rw [mul_comm (G l j) (e i l)]
  rw [show (∑ i,bilinear G (e i) (matrixAct R (e i)))=∑ i,(S.transpose*G*(R*S)) i i from Finset.sum_congr rfl (fun i _=>he i),
    ←Matrix.mul_assoc,actualMatrixTraceCyclic,←Matrix.mul_assoc,hInv,Matrix.one_mul]

theorem actualNormalCurvatureTraceInFrame {n : ℕ} (hn : 1≤n)
    (G R : Matrix (Fin n) (Fin n) ℝ) (v : Vec (Fin n))
    (e : Fin (n-1)→Vec (Fin n)) (hG : G.transpose=G)
    (hv : bilinear G v v=1)
    (hN : ∀ i,bilinear G v (e i)=0)
    (he : ∀ i j,bilinear G (e i) (e j)=if i=j then 1 else 0)
    (hR : matrixAct R v=0) :
    (∑ i,bilinear G (matrixAct R (e i)) (e i))=∑ i,R i i := by
  cases n with
  | zero => omega
  | succ k =>
    let f : Fin (k+1) → Vec (Fin (k+1)) := Fin.snoc e v
    have hf : ∀ i j,bilinear G (f i) (f j)=if i=j then 1 else 0 := by
      intro i j
      refine Fin.lastCases ?_ (fun i=>?_) i <;> refine Fin.lastCases ?_ (fun j=>?_) j
      · simpa [f] using hv
      · simpa [f,Ne.symm (Fin.castSucc_ne_last j)] using hN j
      · rw [bilinearSymmetric G hG]; simpa [f] using hN i
      · simpa [f] using he i j
    have h := actualCurvatureTraceInFrame G R f hf
    have hsum : (∑ i,bilinear G (f i) (matrixAct R (f i)))=
        (∑ i : Fin k,bilinear G (e i) (matrixAct R (e i)))+bilinear G v (matrixAct R v) := by
      rw [Fin.sum_univ_castSucc]; simp [f]
    rw [hsum,hR,show bilinear G v 0=0 by simp [bilinear],add_zero] at h
    rw [←h]
    apply Finset.sum_congr rfl
    intro i hi
    exact bilinearSymmetric G hG _ _

end
end HomogeneousRanders
