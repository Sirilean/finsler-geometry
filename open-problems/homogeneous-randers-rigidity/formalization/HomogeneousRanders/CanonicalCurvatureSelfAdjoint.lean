import HomogeneousRanders.ParallelMetricRate

/-!
# Exact canonical curvature symmetry calculation

The zeroth-order coefficient of the genuine linearized EL equation
is obtained by base differentiation of the canonical force.
The skew identity is differentiated along the original geodesic;
its cancellation proves the algebraic symmetry of gR.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology
open scoped BigOperators

def chartMixedRate {n : ℕ} (L : LocalL n) (q v : Vec (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (∑ k, dX (fun a b => mixedXY L a b i j) q v k*v k)-
    (∑ k, 2*dY (fun a b => mixedXY L a b i j) q v k*spray L q v k)

def chartBaseHessian {n : ℕ} (L : LocalL n) (q v : Vec (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => dX (fun a b => dX L a b i) q v j

theorem localBaseHessianSymm {n : ℕ} (L : LocalL n)
    (q v : Vec (Fin n)) (i j : Fin n)
    (hs : ContDiffAt ℝ ∞ (Function.uncurry L) (q,v)) :
    chartBaseHessian L q v i j=chartBaseHessian L q v j i := by
  let f := fun a => L a v
  have hmap : ContDiffAt ℝ ∞ (fun a : Vec (Fin n) => (a,v)) q := by fun_prop
  have h : ContDiffAt ℝ ∞ f q := by have hx := hs.comp q hmap; exact hx
  have h2 : ContDiffAt ℝ 2 f q := h.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))
  have hd := h.fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)
  have h1 := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (localBasis i) q)
  have h2' := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (localBasis j) q)
  have h1e := congrArg (fun A : Vec (Fin n) →L[ℝ] ℝ => A (localBasis j)) h1.fderiv
  have h2e := congrArg (fun A : Vec (Fin n) →L[ℝ] ℝ => A (localBasis i)) h2'.fderiv
  simp at h1e h2e
  change chartBaseHessian L q v i j=_ at h1e
  change chartBaseHessian L q v j i=_ at h2e
  rw [h1e,h2e]
  exact h2.isSymmSndFDerivAt (by simp) _ _

theorem chartForceBaseDerivative {n : ℕ} (L : LocalL n) (q v : Vec (Fin n))
    (hL : ContDiffAt ℝ ∞ (Function.uncurry L) (q,v)) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => elForce L (q+t • localBasis j) v i)
      ((∑ k, dX (fun a b => mixedXY L a b i j) q v k*v k)-
        chartBaseHessian L q v i j) 0 := by
  have hline := affineHasDerivAt q (localBasis j) 0
  have hhold : ∀ f : LocalL n, ContDiffAt ℝ ∞ (Function.uncurry f) (q,v) →
      HasDerivAt (fun t : ℝ => f (q+t • localBasis j) v) (dX f q v j) 0 := by
    intro f hf
    have hm : ContDiffAt ℝ ∞ (fun a : Vec (Fin n) => (a,v)) q := by fun_prop
    have hb : HasFDerivAt (fun z => f z v) (fderiv ℝ (fun z => f z v) q) (q+(0:ℝ) • localBasis j) := by rw [zero_smul,add_zero]; exact ((hf.comp q hm).differentiableAt (by simp)).hasFDerivAt
    have hd := hb.comp_hasDerivAt (0:ℝ) hline
    simpa [dX] using hd
  have hS : ∀ k, HasDerivAt (fun t : ℝ => mixedXY L (q+t • localBasis j) v i k)
      (dX (fun a b => mixedXY L a b i k) q v j) 0 :=
    fun k => hhold (fun a b => mixedXY L a b i k) (localSmoothPartialX (fun a b => dY L a b i) q v
      (localSmoothPartialY L q v hL i) k)
  have hX := hhold (fun a b => dX L a b i) (localSmoothPartialX L q v hL i)
  have hd := (HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ => (hS k).mul_const (v k))).sub hX
  convert hd using 1
  unfold chartBaseHessian
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hsym := localBaseHessianSymm (fun a b => dY L a b i) q v k j
    (localSmoothPartialY L q v hL i)
  change dX (fun a b => mixedXY L a b i k) q v j=
    dX (fun a b => mixedXY L a b i j) q v k at hsym
  rw [hsym]

/-- Actual zeroth-order coefficient: 2g G_x = S' - L_xx. -/
theorem actualCanonicalBaseCoefficient {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (q v : Vec (Fin n)) (hq : q∈C.U) (hv : v≠0) :
    (2:ℝ) • (gMatrix (chartEnergy F C) q v*sprayBaseMatrix (chartEnergy F C) q v)=
      chartMixedRate (chartEnergy F C) q v-chartBaseHessian (chartEnergy F C) q v := by
  let L := chartEnergy F C
  have hL := actualChartEnergyJointSmooth F C q v hq hv
  have hSpray := actualCanonicalSpraySmooth F C q v hq hv
  ext i j
  let a := fun t : ℝ => q+t • localBasis j
  have hline := affineHasDerivAt q (localBasis j) 0
  have hhold : ∀ f : LocalL n, ContDiffAt ℝ ∞ (Function.uncurry f) (q,v) →
      HasDerivAt (fun t : ℝ => f (a t) v) (dX f q v j) 0 := by
    intro f hf
    have hmap : ContDiffAt ℝ ∞ (fun w : Vec (Fin n) => (w,v)) q := by fun_prop
    have hb : HasFDerivAt (fun z => f z v) (fderiv ℝ (fun z => f z v) q) (q+(0:ℝ) • localBasis j) := by rw [zero_smul,add_zero]; exact ((hf.comp q hmap).differentiableAt (by simp)).hasFDerivAt
    have hd := hb.comp_hasDerivAt (0:ℝ) hline
    simpa [a,dX] using hd
  have hg : ∀ k, HasDerivAt (fun t : ℝ => gMatrix L (a t) v i k)
      (dX (fun a b => gMatrix L a b i k) q v j) 0 :=
    fun k => hhold (fun a b => gMatrix L a b i k) (localGMatrixEntriesSmooth L q v hL i k)
  have hs : ∀ k, HasDerivAt (fun t : ℝ => spray L (a t) v k)
      (dX (sprayComp L k) q v j) 0 :=
    fun k => hhold (sprayComp L k) ((contDiffAt_pi.1 hSpray) k)
  have hsum := (HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ => (hg k).mul (hs k))).const_mul 2
  have hforce := chartForceBaseDerivative L q v hL i j
  have hnear : ∀ᶠ t : ℝ in nhds 0, a t∈C.U := by
    have hc : Continuous a := by unfold a; fun_prop
    exact hc.continuousAt.eventually (C.openU.mem_nhds (by simpa [a] using hq))
  have hevent : (fun t : ℝ => elForce L (a t) v i) =ᶠ[nhds 0]
      (fun t => 2*∑ k, gMatrix L (a t) v i k*spray L (a t) v k) := by
    filter_upwards [hnear] with t ht
    exact (congrFun (actualSprayMetricForce F C (a t) v ht hv) i).symm
  have he := hsum.unique (hforce.congr_of_eventuallyEq hevent.symm)
  simp only [a,zero_smul,add_zero,Finset.sum_add_distrib] at he
  have hmix : (∑ k, dX (fun a b => gMatrix L a b i k) q v j*spray L q v k)=
      ∑ k, dY (fun a b => mixedXY L a b i j) q v k*spray L q v k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [←(actualGDerivativeSymmetry L q v hL i k j).1]
  rw [hmix] at he
  change 2*(∑ k, gMatrix L q v i k*dX (sprayComp L k) q v j)=
    ((∑ k, dX (fun a b => mixedXY L a b i j) q v k*v k)-
      ∑ k, 2*dY (fun a b => mixedXY L a b i j) q v k*spray L q v k)-
      chartBaseHessian L q v i j
  have h2 : (∑ k, 2*dY (fun a b => mixedXY L a b i j) q v k*spray L q v k)=
    2*∑ k, dY (fun a b => mixedXY L a b i j) q v k*spray L q v k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [h2]
  linarith

/-- Pure matrix cancellation for the actual differentiated skew
identity. This lemma is independent of the dimension and does not
assume curvature self-adjointness. -/
theorem curvatureSymmetryFromCanonicalCoefficients {n : ℕ}
    (G Gd N Nd S Sd T R : Matrix (Fin n) (Fin n) ℝ)
    (hG : G.transpose=G) (hGd : Gd.transpose=Gd) (hT : T.transpose=T)
    (hmetric : Gd=N.transpose*G+G*N)
    (hskewd : Gd*N+G*Nd-(Nd.transpose*G+N.transpose*Gd)=Sd-Sd.transpose)
    (hR : G*R=Sd-T-G*Nd-G*N*N) :
    (G*R).transpose=G*R := by
  rw [hR]
  simp only [Matrix.transpose_sub,Matrix.transpose_mul,hG,hT]
  have ht := hGd.symm.trans (congrArg Matrix.transpose hmetric)
  simp only [Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_transpose,hG] at ht
  rw [ht] at hskewd
  rw [←sub_sub_cancel Sd Sd.transpose,←hskewd]
  have hi : Function.Injective (fun A => A - S) := sub_left_injective
  apply hi
  noncomm_ring

end
end HomogeneousRanders
