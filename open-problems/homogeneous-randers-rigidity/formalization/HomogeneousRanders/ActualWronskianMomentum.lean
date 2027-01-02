import HomogeneousRanders.ParallelMetricRate
import HomogeneousRanders.GenericPhaseCommutation

/-! The actual canonical connection Wronskian equals the skew
variation of the true Legendre momentum. The canonical
coefficient identity fixes the sign of the mixed part. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators
open Filter Topology

theorem actualMomentumVariationEntry {n : ℕ} (L : LocalL n)
    (q v : ℝ → Vec (Fin n)) (t : ℝ) (J K : Vec (Fin n))
    (hq : HasDerivAt q J t) (hv : HasDerivAt v K t)
    (hL : ContDiffAt ℝ ∞ (Function.uncurry L) (q t,v t)) (i : Fin n) :
    HasDerivAt (fun s => dY L (q s) (v s) i)
      (matrixAct (chartMixedMatrix L (q t) (v t)) J i+
        matrixAct (gMatrix L (q t) (v t)) K i) t := by
  let f := fun z : Vec (Fin n) × Vec (Fin n) => dY L z.1 z.2 i
  have hf : DifferentiableAt ℝ f (q t,v t) :=
    (localSmoothPartialY L (q t) (v t) hL i).differentiableAt (by simp)
  have h := hf.hasFDerivAt.comp_hasDerivAt t (hq.prodMk hv)
  rw [splitProductDerivative f (q t) (v t) _ _ hf,
    derivativeCoordinateExpansion,derivativeCoordinateExpansion] at h
  convert h using 1
  unfold f matrixAct chartMixedMatrix mixedXY gMatrix
  apply congrArg₂ (·+·) <;> apply Finset.sum_congr rfl <;> intro j hj <;> ring

theorem actualMomentumVariationPairing {n : ℕ} (L : LocalL n)
    (q v : ℝ → Vec (Fin n)) (t : ℝ) (J K w : Vec (Fin n))
    (hq : HasDerivAt q J t) (hv : HasDerivAt v K t)
    (hL : ContDiffAt ℝ ∞ (Function.uncurry L) (q t,v t)) :
    HasDerivAt (fun s => localMomentum L (q s) (v s) w)
      (dot (matrixAct (chartMixedMatrix L (q t) (v t)) J+
        matrixAct (gMatrix L (q t) (v t)) K) w) t := by
  have he : (fun s => localMomentum L (q s) (v s) w)=
      (fun s => ∑ i, w i*dY L (q s) (v s) i) := by
    funext s
    exact derivativeCoordinateExpansion _ _
  rw [he]
  have h := HasDerivAt.fun_sum (u:=Finset.univ)
    (fun i _ => (actualMomentumVariationEntry L q v t J K hq hv hL i).const_mul (w i))
  convert h using 1
  unfold dot
  apply Finset.sum_congr rfl
  intro i hi
  simp [Pi.add_apply]
  ring

theorem canonicalWronskianLinearAlgebra {n : ℕ} (G N S T : Matrix (Fin n) (Fin n) ℝ)
    (hG : G.transpose=G) (hT : T.transpose=T)
    (hmetric : (2:ℝ) • (G*N)=T+S-S.transpose)
    (u w a b : Vec (Fin n)) :
    bilinear G (a+matrixAct N u) w-bilinear G u (b+matrixAct N w)=
    dot (matrixAct G a+matrixAct S u) w-
      dot (matrixAct G b+matrixAct S w) u := by
  have dotTransposeAction (A : Matrix (Fin n) (Fin n) ℝ) (x y : Vec (Fin n)) : dot (matrixAct A x) y = dot x (matrixAct A.transpose y) := by
    unfold dot matrixAct
    simp only [Finset.sum_mul,Finset.mul_sum,Matrix.transpose_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intros; apply Finset.sum_congr rfl; intros; ring
  have htr := congrArg Matrix.transpose hmetric
  simp only [Matrix.transpose_smul,Matrix.transpose_mul,Matrix.transpose_add,
    Matrix.transpose_sub,Matrix.transpose_transpose,hG,hT] at htr
  have hskew : N.transpose*G-G*N=S.transpose-S := by
    ext i j
    have h1 := congrFun (congrFun hmetric i) j
    have h2 := congrFun (congrFun htr i) j
    simp [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul] at h1 h2 ⊢
    linarith
  have hskewp := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => dot u (matrixAct M w)) hskew
  simp only [matrixActSubActual,matrixActMulActual,dotSubRight] at hskewp
  rw [←dotTransposeAction N u (matrixAct G w),
    ←dotTransposeAction S u w,dotSwapActual u (matrixAct S w)] at hskewp
  rw [bilinearAddFirst,bilinearAddSecond,bilinearMatrixPairing,bilinearMatrixPairing,
    bilinearMatrixPairing,bilinearMatrixPairing,dotAddLeft,dotAddLeft]
  rw [dotTransposeAction G a w,hG,dotSwapActual (matrixAct G b) u]
  linarith

theorem actualCanonicalWronskianMomentumSkew {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (q v : ℝ → Vec (Fin n)) (t : ℝ)
    (hqt : q t∈C.U) (hvt : v t≠0)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v ((-2:ℝ) • spray (chartEnergy F C) (q t) (v t)) t)
    (u w a b : Vec (Fin n)) :
    let L := chartEnergy F C
    let G := gMatrix L (q t) (v t)
    let N := sprayVerticalMatrix L (q t) (v t)
    let S := chartMixedMatrix L (q t) (v t)
    bilinear G (a+matrixAct N u) w-bilinear G u (b+matrixAct N w)=
    dot (matrixAct G a+matrixAct S u) w-
      dot (matrixAct G b+matrixAct S w) u := by
  exact canonicalWronskianLinearAlgebra _ _ _ _
    (actualChartMetricSymmetric F C (q t) (v t) hqt hvt)
    (actualChartMetricRateSymmetric F C q v t hqt hvt hq hv)
    (actualCanonicalConnectionMetricIdentity F C (q t) (v t) hqt hvt) u w a b

end
end HomogeneousRanders
