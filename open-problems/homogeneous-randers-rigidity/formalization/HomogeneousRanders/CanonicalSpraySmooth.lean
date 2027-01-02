import HomogeneousRanders.MixedDScalarBridge

/-!
# Actual canonical spray smoothness on the local slit domain

The original smooth metric and chart give smooth chart energy in
(q,v). All partial derivatives and actual g entries are smooth.
Positive chart Hessian gives nonzero determinant, and the
adjugate/determinant inverse is smooth there. This is the required
local vector field for the actual ODE.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open scoped BigOperators

theorem bilinearMatrixPairing {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u w : Vec (Fin n)) :
    bilinear A u w=dot u (matrixAct A w) := by
  unfold bilinear dot matrixAct
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem positiveMatrixDet {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hpos : ∀ u, u≠0 → 0<bilinear A u u) :
    A.det≠0 := by
  have hker : ∀ u, matrixAct A u=0 → u=0 := by
    intro u h
    by_contra hn
    have hp := hpos u hn
    rw [bilinearMatrixPairing,h] at hp
    simp [dot] at hp
  have hi : Function.Injective A.mulVec := by
    intro u w he
    have h : matrixAct A u=matrixAct A w := he
    exact sub_eq_zero.mp (hker (u-w) (by rw [matrixActSubVector,h,sub_self]))
  exact ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_injective_iff_isUnit.mp hi)).ne_zero

theorem actualChartMatrixDet {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (q v : Vec (Fin n)) (hq : q∈C.U) (hv : v≠0) :
    (gMatrix (chartEnergy F C) q v).det≠0 :=
  positiveMatrixDet _ (fun u hu => actualChartMatrixPositive F C q v u hq hv hu)

theorem actualChartEnergyJointSmooth {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (q v : Vec (Fin n)) (hq : q∈C.U) (hv : v≠0) :
    ContDiffAt ℝ ∞ (Function.uncurry (chartEnergy F C)) (q,v) := by
  have hx := C.smoothX.contDiffAt (C.openU.mem_nhds hq)
  have hdx : ContDiffAt ℝ ∞ (fderiv ℝ C.X) q := hx.fderiv_right (by simp)
  have hmap1 := hx.comp (q,v) contDiffAt_fst
  have hmap2 := (hdx.comp (q,v) contDiffAt_fst).clm_apply contDiffAt_snd
  have hpair := hmap1.prodMk hmap2
  have hE := jointEnergySmooth F (C.X q) (fderiv ℝ C.X q v)
    (C.sphereImage q hq) (C.tangentImage q hq v) (chartTangentNonzero C q v hq hv)
  exact hE.comp (q,v) hpair

/-- Smooth differentiation of either local coordinate slot. This is
the ordinary Frechet derivative chain rule on a product chart. -/
theorem localSmoothPartialY {n : ℕ} (L : LocalL n) (q v : Vec (Fin n))
    (h : ContDiffAt ℝ ∞ (Function.uncurry L) (q,v)) (i : Fin n) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun a b => dY L a b i)) (q,v) := by
  let f := fun (z : Vec (Fin n) × Vec (Fin n)) (w : Vec (Fin n)) => L z.1 w
  let g := fun z : Vec (Fin n) × Vec (Fin n) => z.2
  have hm : ContDiffAt ℝ ∞
      (fun z : (Vec (Fin n) × Vec (Fin n)) × Vec (Fin n) => (z.1.1,z.2))
      ((q,v),v) := by fun_prop
  have hf : ContDiffAt ℝ ∞ (Function.uncurry f) ((q,v),g (q,v)) := h.comp (f := fun z : (Vec (Fin n) × Vec (Fin n)) × Vec (Fin n) => (z.1.1,z.2)) ((q,v),v) hm
  have hg : ContDiffAt ℝ ∞ g (q,v) := by fun_prop
  exact (hf.fderiv hg (by simp)).clm_apply contDiffAt_const

theorem localSmoothPartialX {n : ℕ} (L : LocalL n) (q v : Vec (Fin n))
    (h : ContDiffAt ℝ ∞ (Function.uncurry L) (q,v)) (i : Fin n) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun a b => dX L a b i)) (q,v) := by
  let f := fun (z : Vec (Fin n) × Vec (Fin n)) (w : Vec (Fin n)) => L w z.2
  let g := fun z : Vec (Fin n) × Vec (Fin n) => z.1
  have hm : ContDiffAt ℝ ∞
      (fun z : (Vec (Fin n) × Vec (Fin n)) × Vec (Fin n) => (z.2,z.1.2))
      ((q,v),q) := by fun_prop
  have hf : ContDiffAt ℝ ∞ (Function.uncurry f) ((q,v),g (q,v)) := h.comp (f := fun z : (Vec (Fin n) × Vec (Fin n)) × Vec (Fin n) => (z.2,z.1.2)) ((q,v),q) hm
  have hg : ContDiffAt ℝ ∞ g (q,v) := by fun_prop
  exact (hf.fderiv hg (by simp)).clm_apply contDiffAt_const

theorem smoothMatrixDet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (A : E → Matrix (Fin n) (Fin n) ℝ) (z : E)
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun p => A p i j) z) :
    ContDiffAt ℝ ∞ (fun p => (A p).det) z := by
  classical
  simp only [Matrix.det_apply']
  apply ContDiffAt.sum;intro σ _
  apply ContDiffAt.mul contDiffAt_const
  apply contDiffAt_prod;intro i _;exact hA (σ i) i

theorem smoothMatrixInverseEntries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (A : E → Matrix (Fin n) (Fin n) ℝ) (z : E)
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun p => A p i j) z)
    (hne : (A z).det≠0) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun p => (A p)⁻¹ i j) z := by
  have hdet := smoothMatrixDet A z hA
  have hadj : ContDiffAt ℝ ∞ (fun p => (A p).adjugate i j) z := by
    simp only [Matrix.adjugate_apply]
    apply smoothMatrixDet
    intro a b
    by_cases ha : a=j
    · subst a
      simp
      exact contDiffAt_const
    · simpa [Matrix.updateRow,ha] using hA a b
  have h := (hdet.inv hne).mul hadj
  simpa [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul] using h

theorem localGMatrixEntriesSmooth {n : ℕ} (L : LocalL n) (q v : Vec (Fin n))
    (h : ContDiffAt ℝ ∞ (Function.uncurry L) (q,v)) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun z : Vec (Fin n) × Vec (Fin n) => gMatrix L z.1 z.2 i j) (q,v) := by
  exact localSmoothPartialY (fun a b => dY L a b i) q v
    (localSmoothPartialY L q v h i) j

theorem actualCanonicalSpraySmooth {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (q v : Vec (Fin n)) (hq : q∈C.U) (hv : v≠0) :
    ContDiffAt ℝ ∞ (Function.uncurry (spray (chartEnergy F C))) (q,v) := by
  let L := chartEnergy F C
  have hL := actualChartEnergyJointSmooth F C q v hq hv
  let A := fun z : Vec (Fin n) × Vec (Fin n) => gMatrix L z.1 z.2
  have hg : ∀ i j, ContDiffAt ℝ ∞ (fun z => A z i j) (q,v) :=
    localGMatrixEntriesSmooth L q v hL
  have hdet : (A (q,v)).det≠0 := actualChartMatrixDet F C q v hq hv
  have hinv := smoothMatrixInverseEntries A (q,v) hg hdet
  have hforce : ∀ i, ContDiffAt ℝ ∞ (fun z : Vec (Fin n) × Vec (Fin n) =>
      elForce L z.1 z.2 i) (q,v) := by
    intro i
    have hm : ∀ j, ContDiffAt ℝ ∞ (fun z : Vec (Fin n) × Vec (Fin n) =>
        mixedXY L z.1 z.2 i j) (q,v) :=
      fun j => localSmoothPartialX (fun a b => dY L a b i) q v
        (localSmoothPartialY L q v hL i) j
    have hx := localSmoothPartialX L q v hL i
    unfold elForce
    refine ContDiffAt.sub ?_ hx
    apply ContDiffAt.sum;intro j _
    apply ContDiffAt.mul (hm j);fun_prop
  apply contDiffAt_pi.2
  intro i
  unfold Function.uncurry spray
  apply ContDiffAt.mul contDiffAt_const
  apply ContDiffAt.sum;intro j _;exact (hinv i j).mul (hforce j)

end
end HomogeneousRanders
