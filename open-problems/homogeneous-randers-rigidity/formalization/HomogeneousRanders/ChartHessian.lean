import HomogeneousRanders.NormalCurvature

/-!
# Pullback of the actual fibre energy Hessian to a chart

At a fixed base coordinate q the chart tangent map is linear. The
first and second Frechet derivatives therefore transform by the
ordinary linear chain rule, so positivity is inherited from the
original strongly convex metric, not assumed of the chart.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open scoped BigOperators

theorem chartTangentInjective {ι : Type*} [Fintype ι] {n : ℕ}
    (C : SphereChart ι n) (q : Vec (Fin n)) (hq : q∈C.U) :
    Function.Injective (fderiv ℝ C.X q) := by
  intro u v huv
  have hw : Tangent (C.X q) (fderiv ℝ C.X q u) := C.tangentImage q hq u
  obtain ⟨z,hz,hunique⟩ := C.tangentBijective q hq _ hw
  exact (hunique u rfl).trans (hunique v huv.symm).symm

theorem chartTangentNonzero {ι : Type*} [Fintype ι] {n : ℕ}
    (C : SphereChart ι n) (q v : Vec (Fin n)) (hq : q∈C.U)
    (hv : v≠0) :
    fderiv ℝ C.X q v≠0 := by
  intro h
  apply hv
  apply chartTangentInjective C q hq
  simpa using h

theorem chartEnergySmoothAtVelocity {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (q v : Vec (Fin n)) (hq : q∈C.U) (hv : v≠0) :
    ContDiffAt ℝ ∞ (chartEnergy F C q) v := by
  have h := fibreEnergyContDiffAt F (C.X q) (fderiv ℝ C.X q v)
    (C.sphereImage q hq) (C.tangentImage q hq v)
    (chartTangentNonzero C q v hq hv)
  exact h.comp v (fderiv ℝ C.X q).contDiff.contDiffAt

/-- First chart derivative at nonzero fibre velocity. -/
theorem chartEnergyFirstDerivative {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) :
    fderiv ℝ (chartEnergy F C q) v =
      (fderiv ℝ (energy F.F (C.X q)) (fderiv ℝ C.X q v)).comp
        (fderiv ℝ C.X q) := by
  have h := (fibreEnergyContDiffAt F (C.X q) (fderiv ℝ C.X q v)
    (C.sphereImage q hq) (C.tangentImage q hq v)
    (chartTangentNonzero C q v hq hv)).differentiableAt (by simp)
  exact (h.hasFDerivAt.comp v (fderiv ℝ C.X q).hasFDerivAt).fderiv

/-- Differentiate the exact first coordinate derivative along an
arbitrary chart tangent direction. -/
theorem chartEnergySecondDerivative {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v u w : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) :
    ((fderiv ℝ (fderiv ℝ (chartEnergy F C q)) v) u) w=
      fibreHessian F.F (C.X q) (fderiv ℝ C.X q v)
        (fderiv ℝ C.X q u) (fderiv ℝ C.X q w) := by
  let A := fderiv ℝ C.X q
  let E := energy F.F (C.X q)
  have h := (fibreEnergyContDiffAt F (C.X q) (A v)
    (C.sphereImage q hq) (C.tangentImage q hq v)
    (chartTangentNonzero C q v hq hv)).fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)
  have hline := affineHasDerivAt v u 0
  have hA : HasDerivAt (fun t : ℝ => A (v+t • u)) (A u) 0 :=
    A.hasFDerivAt.comp_hasDerivAt (0:ℝ) hline
  have hb : HasFDerivAt (fderiv ℝ E) (fderiv ℝ (fderiv ℝ E) (A v)) (A (v+(0:ℝ) • u)) := by simpa [E] using h.hasFDerivAt
  have hclm := hb.comp_hasDerivAt (0:ℝ) hA
  have hd1 : HasDerivAt (fun t : ℝ => fderiv ℝ E (A (v+t • u)) (A w))
      (fibreHessian F.F (C.X q) (A v) (A u) (A w)) 0 := by
    simpa [E,fibreHessian] using hclm.clm_apply (hasDerivAt_const (0:ℝ) (A w))
  have hs := (chartEnergySmoothAtVelocity F C q v hq hv).fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)
  have hb2 : HasFDerivAt (fderiv ℝ (chartEnergy F C q)) (fderiv ℝ (fderiv ℝ (chartEnergy F C q)) v) (v+(0:ℝ) • u) := by simpa using hs.hasFDerivAt
  have hd2clm := hb2.comp_hasDerivAt (0:ℝ) hline
  have hd2 : HasDerivAt (fun t : ℝ => fderiv ℝ (chartEnergy F C q) (v+t • u) w)
      (((fderiv ℝ (fderiv ℝ (chartEnergy F C q)) v) u) w) 0 := by
    simpa using hd2clm.clm_apply (hasDerivAt_const (0:ℝ) w)
  have hnear : ∀ᶠ t : ℝ in nhds 0, v+t • u≠0 := by
    have hc : Continuous (fun t : ℝ => v+t • u) := by fun_prop
    exact hc.continuousAt.eventually_ne (by simpa using hv)
  have heq : (fun t : ℝ => fderiv ℝ E (A (v+t • u)) (A w)) =ᶠ[nhds 0]
      (fun t : ℝ => fderiv ℝ (chartEnergy F C q) (v+t • u) w) := by
    filter_upwards [hnear] with t ht
    rw [chartEnergyFirstDerivative F C q _ hq ht]
    rfl
  exact hd2.unique (hd1.congr_of_eventuallyEq heq.symm)

theorem actualChartHessianPositive {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (q v u : Vec (Fin n)) (hq : q∈C.U) (hv : v≠0) (hu : u≠0) :
    0<((fderiv ℝ (fderiv ℝ (chartEnergy F C q)) v) u) u := by
  rw [chartEnergySecondDerivative F C q v u u hq hv]
  exact F.strongConvex (C.X q) _ _ (C.sphereImage q hq)
    (C.tangentImage q hq v) (chartTangentNonzero C q v hq hv)
    (C.tangentImage q hq u) (chartTangentNonzero C q u hq hu)

/-- Reconstruct the actual Hessian bilinear form by finite basis
expansion. The matrix entry definition agrees with the second
derivative evaluated on the coordinate basis. -/
theorem hessianBilinearExpansion {n : ℕ} (A : Vec (Fin n) →L[ℝ] Vec (Fin n) →L[ℝ] ℝ)
    (u w : Vec (Fin n)) :
    A u w=∑ i, ∑ j, A (localBasis j) (localBasis i)*u j*w i := by
  conv_lhs => rw [←basisExpansion u,map_sum]
  simp only [ContinuousLinearMap.sum_apply,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  conv_lhs => rw [←basisExpansion w,map_sum,Finset.mul_sum]
  simp only [map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- The actual matrix g is positive definite on the coordinate
fibre. The diagonal bilinear form does not require an additional
Hessian symmetry assumption. -/
theorem actualChartMatrixPositive {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (q v u : Vec (Fin n)) (hq : q∈C.U) (hv : v≠0) (hu : u≠0) :
    0<bilinear (gMatrix (chartEnergy F C) q v) u u := by
  let L := chartEnergy F C
  let H := fderiv ℝ (fderiv ℝ (L q)) v
  have hs := (chartEnergySmoothAtVelocity F C q v hq hv).fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)
  have he : ∀ i j, gMatrix L q v i j=H (localBasis j) (localBasis i) := by
    intro i j
    unfold gMatrix dY
    let e := localBasis i
    have hd := hs.hasFDerivAt
    have hall := hd.clm_apply (hasFDerivAt_const e v)
    have hder := hall.fderiv
    change fderiv ℝ (fun z => fderiv ℝ (L q) z e) v (localBasis j)=_
    rw [hder]
    simp [H,L,e]
  have hp := actualChartHessianPositive F C q v u hq hv hu
  change 0<H u u at hp
  rw [hessianBilinearExpansion H u u] at hp
  change 0<bilinear (gMatrix L q v) u u
  convert hp using 1
  unfold bilinear
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  rw [he]
  ring

end
end HomogeneousRanders
