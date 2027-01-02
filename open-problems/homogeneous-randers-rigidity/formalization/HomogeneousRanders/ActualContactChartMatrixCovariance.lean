import HomogeneousRanders.ActualContactChartExteriorReadout

/-! Exact finite-coordinate registration of the derivative of
a phase transition. Naturality of dα then gives the congruence
of the literal mixed/Hessian block matrices and the local
absolute Jacobian density equality. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators

def phaseBasis {n : ℕ} : PhaseIndex n→ChartPhase n
  | Sum.inl i => (localBasis i,0)
  | Sum.inr i => (0,localBasis i)

def phaseComponent {n : ℕ} (u : ChartPhase n) : PhaseIndex n→ℝ
  | Sum.inl i => u.1 i
  | Sum.inr i => u.2 i

theorem phaseBasisExpand {n : ℕ} (u : ChartPhase n) :
    (∑ i,phaseComponent u i • phaseBasis i)=u := by
  rw [Fintype.sum_sum_type]
  apply Prod.ext
  · simp [phaseBasis,phaseComponent,Prod.fst_sum,basisExpansion]
  · simp [phaseBasis,phaseComponent,Prod.snd_sum,basisExpansion]

def phaseLinearMatrix {n : ℕ} (A : ChartPhase n→L[ℝ]ChartPhase n) :
    Matrix (PhaseIndex n) (PhaseIndex n) ℝ :=
  fun i j=>phaseComponent (A (phaseBasis j)) i

theorem phaseComponentLinearExpansion {n : ℕ}
    (A : ChartPhase n→L[ℝ]ChartPhase n) (u : ChartPhase n) (i : PhaseIndex n) :
    phaseComponent (A u) i=∑ j,phaseLinearMatrix A i j*phaseComponent u j := by
  conv_lhs => rw [←phaseBasisExpand u,map_sum]
  cases i with
  | inl i => simp [phaseComponent,phaseLinearMatrix,map_smul,Prod.fst_sum,mul_comm]
  | inr i => simp [phaseComponent,phaseLinearMatrix,map_smul,Prod.snd_sum,mul_comm]

theorem phasePairingTranspose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (a c : Vec (Fin n)) :
    (∑ i, ∑ j, a i*M j i*c j)=dot (matrixAct M a) c := by
  rw [Finset.sum_comm]
  unfold dot matrixAct
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem phasePairingDirect {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (a c : Vec (Fin n)) :
    (∑ i, ∑ j, a i*M i j*c j)=dot (matrixAct M c) a := by
  unfold dot matrixAct
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem actualContactTwoMatrixPairing {n : ℕ} (L : LocalL n) (q v : Vec (Fin n))
    (u w : ChartPhase n) :
    (∑ i,∑ j,phaseComponent u i*chartContactTwoMatrix L q v i j*phaseComponent w j)=
      actualChartContactTwoForm L q v u.1 u.2 w.1 w.2 := by
  let M : Matrix (Fin n) (Fin n) ℝ := mixedXY L q v
  let G := gMatrix L q v
  have hblock : chartContactTwoMatrix L q v=Matrix.fromBlocks (M.transpose-M) (-G) G.transpose 0 := rfl
  rw [hblock]
  simp only [Fintype.sum_sum_type,phaseComponent,Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
    Matrix.sub_apply,Matrix.transpose_apply,Matrix.neg_apply,Matrix.zero_apply,
    mul_zero,zero_mul,Finset.sum_const_zero,add_zero,
    mul_sub,sub_mul,mul_neg,neg_mul,Finset.sum_sub_distrib,Finset.sum_neg_distrib,Finset.sum_add_distrib,
    phasePairingDirect]
  unfold actualChartContactTwoForm actualChartHilbertDerivative
  simp only [dotAddLeft]
  rw [←phasePairingDirect (fun i j => M j i) u.1 w.1, ←phasePairingDirect (fun i j => G j i) u.2 w.1, phasePairingTranspose M, phasePairingTranspose G]
  unfold M G
  ring

theorem phaseContactMatrixBasisReadout {n : ℕ}
    (L : LocalL n) (q v : Vec (Fin n)) (i j : PhaseIndex n) :
    actualChartContactTwoForm L q v (phaseBasis i).1 (phaseBasis i).2
      (phaseBasis j).1 (phaseBasis j).2=chartContactTwoMatrix L q v i j := by
  cases i <;> cases j <;>
    simp [actualChartContactTwoForm,actualChartHilbertDerivative,phaseBasis,
      chartContactTwoMatrix,Matrix.fromBlocks,dot,matrixAct,localBasis,
      mul_ite,Finset.sum_ite_eq']

theorem actualPhaseJacobianCongruence {n : ℕ} (L M : LocalL n)
    (q v r w : Vec (Fin n)) (A : ChartPhase n→L[ℝ]ChartPhase n)
    (h : ∀ u z, actualChartContactTwoForm M r w (A u).1 (A u).2 (A z).1 (A z).2=
      actualChartContactTwoForm L q v u.1 u.2 z.1 z.2) :
    (phaseLinearMatrix A).transpose * chartContactTwoMatrix M r w * phaseLinearMatrix A=
      chartContactTwoMatrix L q v := by
  ext i j
  rw [←phaseContactMatrixBasisReadout L q v i j,←h (phaseBasis i) (phaseBasis j),
    ←actualContactTwoMatrixPairing]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,phaseLinearMatrix]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_mul]

theorem actualChartPhaseDensityCovariance {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C D : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (ht : C.X q∈D.X '' D.U) (hv : v≠0) :
    let z := actualPhaseTransition C D (q,v)
    let A := phaseLinearMatrix (fderiv ℝ (actualPhaseTransition C D) (q,v))
    |A.det| * |(gMatrix (chartEnergy F D) z.1 z.2).det|=
      |(gMatrix (chartEnergy F C) q v).det| := by
  let z := actualPhaseTransition C D (q,v)
  let B := fderiv ℝ (actualPhaseTransition C D) (q,v)
  have hzq : z.1∈D.U := chartInverseInDomain D _ ht
  have hzv : z.2≠0 := by
    intro h
    apply hv
    exact actualChartTransitionDerivativeInjective C D q hq ht (by change z.2=_;rw [h,map_zero])
  have hform : ∀ u w,actualChartContactTwoForm (chartEnergy F D) z.1 z.2
      (B u).1 (B u).2 (B w).1 (B w).2=
      actualChartContactTwoForm (chartEnergy F C) q v u.1 u.2 w.1 w.2 := by
    intro u w
    have h := actualChartHilbertExteriorPullback F C D q v u w hq ht hv
    rw [actualChartExteriorReadout F C q v u w hq hv,
      actualChartExteriorReadout F D z.1 z.2 (B u) (B w) hzq hzv] at h
    exact h.symm
  exact actualSymplecticDensityChange (chartEnergy F C) (chartEnergy F D)
    q v z.1 z.2 (phaseLinearMatrix B)
    (actualPhaseJacobianCongruence _ _ _ _ _ _ B hform)

end
end HomogeneousRanders
