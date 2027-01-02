import HomogeneousRanders.ActualCurvatureSymmetry

/-!
# Actual degree-two spray homogeneity

The positive degree-two homogeneity of the original Finsler energy
transfers to the chart. The true velocity Hessian is degree zero,
the base derivative degree two and the mixed derivative degree one.
The resulting canonical spray is degree two and its vertical
derivative obeys Euler's identity N v=2G.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

theorem chartEnergyScale {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (a : ℝ) (ha : 0<a) :
    chartEnergy F C q (a • v)=a^2*chartEnergy F C q v := by
  unfold chartEnergy
  rw [map_smul]
  exact energyNonnegativeScale F (C.X q) (fderiv ℝ C.X q v)
    (C.sphereImage q hq) (C.tangentImage q hq v) a ha.le

theorem chartDYScale {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) (a : ℝ) (ha : 0<a) (i : Fin n) :
    dY (chartEnergy F C) q (a • v) i=a*dY (chartEnergy F C) q v i := by
  unfold dY
  rw [chartEnergyFirstDerivative F C q (a • v) hq (smul_ne_zero (ne_of_gt ha) hv),
    chartEnergyFirstDerivative F C q v hq hv]
  change fderiv ℝ (energy F.F (C.X q)) (fderiv ℝ C.X q (a • v))
      (fderiv ℝ C.X q (localBasis i)) =
    a*fderiv ℝ (energy F.F (C.X q)) (fderiv ℝ C.X q v)
      (fderiv ℝ C.X q (localBasis i))
  rw [map_smul]
  exact energyDerivativePositiveScale F (C.X q) _ _ a (C.sphereImage q hq)
    (C.tangentImage q hq v) (C.tangentImage q hq _) (chartTangentNonzero C q v hq hv) ha

theorem chartDXScale {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) (a : ℝ) (ha : 0<a) (i : Fin n) :
    dX (chartEnergy F C) q (a • v) i=a^2*dX (chartEnergy F C) q v i := by
  let L := chartEnergy F C
  have hmap1 : ContDiffAt ℝ ∞ (fun x : Vec (Fin n) => (x,a • v)) q := by fun_prop
  have hmap2 : ContDiffAt ℝ ∞ (fun x : Vec (Fin n) => (x,v)) q := by fun_prop
  have h1 := ((actualChartEnergyJointSmooth F C q (a • v) hq (smul_ne_zero (ne_of_gt ha) hv)).comp q hmap1).differentiableAt (by simp)
  have h2 := ((actualChartEnergyJointSmooth F C q v hq hv).comp q hmap2).differentiableAt (by simp)
  have he : (fun x => a^2*L x v) =ᶠ[nhds q] (fun x => L x (a • v)) := by
    filter_upwards [C.openU.mem_nhds hq] with x hx
    exact (chartEnergyScale F C x v hx a ha).symm
  have hh := (h2.hasFDerivAt.const_mul (a^2)).congr_of_eventuallyEq he.symm
  have hder := congrArg (fun A : Vec (Fin n) →L[ℝ] ℝ => A (localBasis i)) (h1.hasFDerivAt.unique hh)
  exact hder

theorem chartMixedXYScale {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) (a : ℝ) (ha : 0<a) (i j : Fin n) :
    mixedXY (chartEnergy F C) q (a • v) i j=a*mixedXY (chartEnergy F C) q v i j := by
  let L := chartEnergy F C
  let f := fun z w => dY L z w i
  have hmap1 : ContDiffAt ℝ ∞ (fun x : Vec (Fin n) => (x,a • v)) q := by fun_prop
  have hmap2 : ContDiffAt ℝ ∞ (fun x : Vec (Fin n) => (x,v)) q := by fun_prop
  have hL1 := actualChartEnergyJointSmooth F C q (a • v) hq (smul_ne_zero (ne_of_gt ha) hv)
  have hL2 := actualChartEnergyJointSmooth F C q v hq hv
  have h1 := ((localSmoothPartialY L q (a • v) hL1 i).comp q hmap1).differentiableAt (by simp)
  have h2 := ((localSmoothPartialY L q v hL2 i).comp q hmap2).differentiableAt (by simp)
  have he : (fun x => a*f x v) =ᶠ[nhds q] (fun x => f x (a • v)) := by
    filter_upwards [C.openU.mem_nhds hq] with x hx
    exact (chartDYScale F C x v hx hv a ha i).symm
  have hh := (h2.hasFDerivAt.const_mul a).congr_of_eventuallyEq he.symm
  exact congrArg (fun A : Vec (Fin n) →L[ℝ] ℝ => A (localBasis j)) (h1.hasFDerivAt.unique hh)

theorem chartGScale {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) (a : ℝ) (ha : 0<a) :
    gMatrix (chartEnergy F C) q (a • v)=gMatrix (chartEnergy F C) q v := by
  ext i j
  let L := chartEnergy F C
  have h1 := (chartEnergySmoothAtVelocity F C q (a • v) hq (smul_ne_zero (ne_of_gt ha) hv)).fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)
  have h2 := (chartEnergySmoothAtVelocity F C q v hq hv).fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)
  have h1e := congrArg (fun A : Vec (Fin n) →L[ℝ] ℝ => A (localBasis j))
    (h1.hasFDerivAt.clm_apply (hasFDerivAt_const (localBasis i) (a • v))).fderiv
  have h2e := congrArg (fun A : Vec (Fin n) →L[ℝ] ℝ => A (localBasis j))
    (h2.hasFDerivAt.clm_apply (hasFDerivAt_const (localBasis i) v)).fderiv
  simp at h1e h2e
  change gMatrix L q (a • v) i j=((fderiv ℝ (fderiv ℝ (L q)) (a • v)) (localBasis j)) (localBasis i) at h1e
  change gMatrix L q v i j=((fderiv ℝ (fderiv ℝ (L q)) v) (localBasis j)) (localBasis i) at h2e
  unfold L at h1e h2e
  rw [h1e,h2e,chartEnergySecondDerivative F C q (a • v) _ _ hq (smul_ne_zero (ne_of_gt ha) hv),
    chartEnergySecondDerivative F C q v _ _ hq hv,map_smul]
  exact actualPrimalHessianScale F (C.X q) _ _ _ a (C.sphereImage q hq)
    (C.tangentImage q hq v) (C.tangentImage q hq _) (C.tangentImage q hq _)
    (chartTangentNonzero C q v hq hv) ha

theorem actualCanonicalSprayScale {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) (a : ℝ) (ha : 0<a) :
    spray (chartEnergy F C) q (a • v)=a^2 • spray (chartEnergy F C) q v := by
  have hforce : elForce (chartEnergy F C) q (a • v)=a^2 • elForce (chartEnergy F C) q v := by
    funext i
    unfold elForce
    simp only [Pi.smul_apply,smul_eq_mul,chartDXScale F C q v hq hv a ha]
    rw [mul_sub,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [chartMixedXYScale F C q v hq hv a ha]
    ring
  unfold spray
  funext i
  rw [chartGScale F C q v hq hv a ha]
  change (1/2:ℝ)*∑ j, ((gMatrix (chartEnergy F C) q v)⁻¹) i j*
      elForce (chartEnergy F C) q (a • v) j=_
  rw [hforce]
  simp only [Pi.smul_apply,smul_eq_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl;intros;ring

theorem actualCanonicalSprayEuler {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) :
    matrixAct (sprayVerticalMatrix (chartEnergy F C) q v) v=
      (2:ℝ) • spray (chartEnergy F C) q v := by
  let L := chartEnergy F C
  have hs := actualCanonicalSpraySmooth F C q v hq hv
  have hmap : ContDiffAt ℝ ∞ (fun w : Vec (Fin n) => (q,w)) v := by fun_prop
  have h := (hs.comp v hmap).differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ => t • v) v 1 := by
    simpa using (hasDerivAt_id (1:ℝ)).smul_const v
  have h1 : HasDerivAt (fun t : ℝ => spray L q (t • v))
      (fderiv ℝ (spray L q) v v) 1 := by
    have hb : HasFDerivAt (spray L q) (fderiv ℝ (spray L q) v) ((1:ℝ) • v) := by rw [one_smul];exact h.hasFDerivAt
    exact hb.comp_hasDerivAt (1:ℝ) hline
  have h2 : HasDerivAt (fun t : ℝ => t^2 • spray L q v) ((2:ℝ) • spray L q v) 1 := by
    simpa using ((hasDerivAt_id (1:ℝ)).pow 2).smul_const (spray L q v)
  have he : (fun t : ℝ => t^2 • spray L q v)=ᶠ[nhds 1]
      (fun t => spray L q (t • v)) := by
    filter_upwards [lt_mem_nhds (show (0:ℝ)<1 by norm_num)] with t ht
    exact (actualCanonicalSprayScale F C q v hq hv t ht).symm
  have heuler := h1.unique (h2.congr_of_eventuallyEq he.symm)
  funext i
  have hcoord := (ContinuousLinearMap.proj i).hasFDerivAt.comp v h.hasFDerivAt
  have hentry : ∀ j, dY (sprayComp L i) q v j=(fderiv ℝ (spray L q) v (localBasis j)) i := by
    intro j
    exact congrArg (fun A : Vec (Fin n) →L[ℝ] ℝ => A (localBasis j)) hcoord.fderiv
  change (∑ j, dY (sprayComp L i) q v j*v j)=_
  -- Use the actual scalar coordinate derivative rather than an
  -- expansion of an arbitrary matrix action.
  have hsum := derivativeCoordinateExpansion (fderiv ℝ (sprayComp L i q) v) v
  have hcoordV := congrArg (fun A : Vec (Fin n) →L[ℝ] ℝ => A v) hcoord.fderiv
  change fderiv ℝ (sprayComp L i q) v v=(fderiv ℝ (spray L q) v v) i at hcoordV
  rw [hsum] at hcoordV
  rw [heuler] at hcoordV
  simpa [dY,sprayComp,mul_comm] using hcoordV

end
end HomogeneousRanders
