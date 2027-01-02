import HomogeneousRanders.DualHessianDecomposition
open scoped ContDiff

/-!
# Radial kernel of the actual support Hessian

Positive support homogeneity implies degree-zero first derivative
along tangent directions. Differentiating at scale one gives the
radial kernel used in the restricted normal inverse.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology

theorem supportDerivativePositiveScale {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p u : Vec ι) (a : ℝ)
    (hx : OnSphere x) (hp : Tangent x p) (hu : Tangent x u)
    (hpn : p≠0) (ha : 0<a) :
    fderiv ℝ (support F.F x) (a • p) u=fderiv ℝ (support F.F x) p u := by
  let H := support F.F x
  have hap := tangentScaled x p a hp
  have han := smul_ne_zero (ne_of_gt ha) hpn
  have hS1 := (actualAmbientSupportSmooth F x (a • p) hx hap han).differentiableAt (by simp)
  have hS2 := (actualAmbientSupportSmooth F x p hx hp hpn).differentiableAt (by simp)
  have h1 : HasDerivAt (fun t : ℝ => H (a • p+t • (a • u)))
      (a*fderiv ℝ H (a • p) u) 0 := by
    simpa [H,map_smul] using (show HasFDerivAt H (fderiv ℝ H (a • p)) (a • p+(0:ℝ) • (a • u)) by simpa [H] using hS1.hasFDerivAt).comp_hasDerivAt (0:ℝ) (affineHasDerivAt (a • p) (a • u) 0)
  have h2' : HasDerivAt (fun t : ℝ => H (p+t • u)) (fderiv ℝ H p u) 0 := by
    simpa [H] using (show HasFDerivAt H (fderiv ℝ H p) (p+(0:ℝ) • u) by simpa [H] using hS2.hasFDerivAt).comp_hasDerivAt (0:ℝ) (affineHasDerivAt p u 0)
  have h2 := h2'.const_mul a
  have hnear : ∀ᶠ t : ℝ in nhds 0, p+t • u≠0 := by
    have hc : Continuous (fun t : ℝ => p+t • u) := by fun_prop
    exact hc.continuousAt.eventually (isOpen_compl_singleton.mem_nhds (by simpa using hpn))
  have he : (fun t : ℝ => a*H (p+t • u)) =ᶠ[nhds 0]
      (fun t => H (a • p+t • (a • u))) := by
    filter_upwards [hnear] with t ht
    rw [show a • p+t • (a • u)=a • (p+t • u) by rw [smul_add,smul_smul,smul_smul,mul_comm t a]]
    exact (supportHomogeneousPositive F x (p+t • u) a ha hx (tangentAffine x p u hp hu t) ht).symm
  exact mul_left_cancel₀ (ne_of_gt ha) (h1.unique (h2.congr_of_eventuallyEq he.symm))

theorem supportHessianRadialActual {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p u : Vec ι)
    (hx : OnSphere x) (hp : Tangent x p) (hu : Tangent x u) (hpn : p≠0) :
    supportHessian F x p p u=0 := by
  let H := support F.F x
  have hs := (actualAmbientSupportSmooth F x p hx hp hpn).fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)
  have ht : HasDerivAt (fun t : ℝ => t • p) p 1 := by
    simpa using (hasDerivAt_id (1:ℝ)).smul_const p
  have hclm := (show HasFDerivAt (fderiv ℝ H) (fderiv ℝ (fderiv ℝ H) p) ((1:ℝ) • p) by simpa [H] using hs.hasFDerivAt).comp_hasDerivAt (1:ℝ) ht
  have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ H (t • p) u)
      (supportHessian F x p p u) 1 := by
    simpa [H,supportHessian] using hclm.clm_apply (hasDerivAt_const (1:ℝ) u)
  have he : (fun _ : ℝ => fderiv ℝ H p u) =ᶠ[nhds 1]
      (fun t => fderiv ℝ H (t • p) u) := by
    filter_upwards [lt_mem_nhds (show (0:ℝ)<1 by norm_num)] with t ht
    exact (supportDerivativePositiveScale F x p u t hx hp hu hpn ht).symm
  exact h1.unique ((hasDerivAt_const (1:ℝ) (fderiv ℝ H p u)).congr_of_eventuallyEq he.symm)

end
end HomogeneousRanders
