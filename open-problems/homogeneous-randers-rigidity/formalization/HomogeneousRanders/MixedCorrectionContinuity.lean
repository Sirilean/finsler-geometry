import HomogeneousRanders.ScalarJacobiFundamental

/-!
# Continuity of the actual mixed correction D

On the interior mixed ball, the actual profile is smooth, c is
positive, and det(cI+QM) is nonzero. Therefore D is continuous
using the genuine matrix inverse. This supplies the t↓0 limit in
the scalar Gram argument.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

theorem actualPhiCContinuous {k : ℕ} (hk : 2≤k)
    (F : SphereMetric (QIndex k)) (v : Vec (Fin 3)) (hv : dot v v<1) :
    ContinuousAt (phiC hk F) v := by
  let Φ := phiFromSupport hk F
  have hs := mixedProfileSmoothAt hk F v hv
  have hd := hs.fderiv_right (m := ∞) (by simp) |>.continuousAt
  have hpair := hd.clm_apply continuous_id.continuousAt
  have h := hs.continuousAt.sub hpair
  have heq : phiC hk F=(fun w => Φ w-fderiv ℝ Φ w w) :=
    funext (phiCActualDerivative hk F)
  rwa [heq]

theorem actualPhiHessContinuous {k : ℕ} (hk : 2≤k)
    (F : SphereMetric (QIndex k)) (v : Vec (Fin 3)) (hv : dot v v<1) :
    ContinuousAt (phiHess hk F) v := by
  let Φ := phiFromSupport hk F
  have hs := mixedProfileSmoothAt hk F v hv
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ Φ) v := hs.fderiv_right (by simp)
  have hdd := hd.fderiv_right (m := ∞) (by simp) |>.continuousAt
  let Q := fun z : Vec (Fin 3) => (fun i j =>
    ((fderiv ℝ (fderiv ℝ Φ) z) (localBasis j)) (localBasis i) : Matrix (Fin 3) (Fin 3) ℝ)
  have hQ : ContinuousAt Q v := by
    apply continuousAt_pi.2
    intro i
    apply continuousAt_pi.2
    intro j
    exact (hdd.clm_apply continuousAt_const).clm_apply continuousAt_const
  have hnear : ∀ᶠ z in nhds v, dot z z<1 :=
    selfDotContinuous.continuousAt.eventually (gt_mem_nhds hv)
  have he : Q =ᶠ[nhds v] phiHess hk F := by
    filter_upwards [hnear] with z hz
    ext i j
    exact (phiHessEntry hk F z hz i j).symm
  exact hQ.congr he

theorem actualMixedMContinuous : Continuous mixedM := by
  apply continuous_matrix
  intro i j
  unfold mixedM
  simp only [Matrix.sub_apply,Matrix.of_apply]
  fun_prop

theorem actualMixedDContinuous {k : ℕ} (hk : 2≤k)
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (v : Vec (Fin 3)) (hv : dot v v<1) :
    ContinuousAt (mixedD hk F) v := by
  let c := phiC hk F
  let Q := phiHess hk F
  let A := fun z : Vec (Fin 3) =>
    c z • (1 : Matrix (Fin 3) (Fin 3) ℝ)+Q z*mixedM z
  have hc := actualPhiCContinuous hk F v hv
  have hQ := actualPhiHessContinuous hk F v hv
  have hA : ContinuousAt A v :=
    (hc.smul continuousAt_const).add (hQ.mul actualMixedMContinuous.continuousAt)
  have hval := actualMixedCPositiveAndDet k hk F hF v hv
  have hAne : (A v).det≠0 := hval.2
  have hInv : ContinuousAt (fun z => (A z)⁻¹) v := by
    have h := continuousAt_matrix_inv (A v)
      (by simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ hAne)
    exact h.comp hA
  exact ((hc.inv₀ (ne_of_gt hval.1)).neg).smul (hInv.mul hQ)

end
end HomogeneousRanders
