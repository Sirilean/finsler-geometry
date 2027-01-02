import HomogeneousRanders.MixedSupportFirstDerivative

/-!
# Actual mixed normal Hessian B=cI+L* Q L

At the unit covector n, normal Z,W satisfy <n,Z>=<n,W>=0.
Differentiate the true support first-derivative identity along Z.
Only the derivative of <p,W> contributes from its first term,
and the derivative of the normalized moment is LZ. This proves
the original mixed Hessian formula, not just its algebraic shape.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

theorem actualMixedNormalHessian {k : ℕ}
    (hk : 2≤k) (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (x p Z W : Vec (QIndex k)) (hx : OnSphere x) (hp : Tangent x p)
    (hpp : dot p p=1) (hZ : Tangent x Z) (hW : Tangent x W)
    (hZp : dot p Z=0) (hWp : dot p W=0)
    (hv : dot (momentCoordinates x p) (momentCoordinates x p)<1) :
    supportHessian F x p Z W =
      phiC hk F (momentCoordinates x p)*dot Z W+
      ((fderiv ℝ (fderiv ℝ (phiFromSupport hk F)) (momentCoordinates x p))
        (momentCoordinates x Z)) (momentCoordinates x W) := by
  let H := support F.F x
  let Φ := phiFromSupport hk F
  let v := momentCoordinates x p
  let LZ := momentCoordinates x Z
  let LW := momentCoordinates x W
  let V := fun t : ℝ => (roundLength (p+t • Z))⁻¹ • momentCoordinates x (p+t • Z)
  let R := fun t : ℝ => roundLength (p+t • Z)
  let c := fun t : ℝ => phiC hk F (V t)
  have hpn : p≠0 := by intro h; rw [h] at hpp; simp [dot] at hpp
  have hR0 : R 0=1 := by simp [R,roundLength,hpp]
  have hV0 : V 0=v := by simp [V,roundLength,hpp,v]
  have hVd : HasDerivAt V LZ 0 := normalMomentDerivative x p Z hpp hZp
  have hRd : HasDerivAt R 0 0 := by
    simpa [R,hZp] using roundLengthDirectionalDerivative p Z hpn
  have hΦs := mixedProfileSmoothAt hk F v hv
  have hA : DifferentiableAt ℝ (fderiv ℝ Φ) v := hΦs.fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)
  have hcDiff : DifferentiableAt ℝ c 0 := by
    have hΦ0 : DifferentiableAt ℝ Φ (V 0) := by rw [hV0]; exact hΦs.differentiableAt (by simp)
    have hA0 : DifferentiableAt ℝ (fderiv ℝ Φ) (V 0) := by rwa [hV0]
    have hΦ : DifferentiableAt ℝ (fun t => Φ (V t)) 0 :=
      hΦ0.comp 0 hVd.differentiableAt
    have hA' : DifferentiableAt ℝ (fun t => fderiv ℝ Φ (V t)) 0 :=
      hA0.comp 0 hVd.differentiableAt
    have hd := hA'.clm_apply hVd.differentiableAt
    have he : c=(fun t => Φ (V t)-(fderiv ℝ Φ (V t)) (V t)) := by
      funext t
      exact phiCActualDerivative hk F (V t)
    rw [he]
    exact hΦ.sub hd
  have hDcoeff : DifferentiableAt ℝ (fun t => c t*(R t)⁻¹) 0 :=
    hcDiff.mul (hRd.differentiableAt.inv (by rw [hR0]; norm_num))
  have hpair : (fun t : ℝ => dot (p+t • Z) W)=(fun t => t*dot Z W) := by
    funext t
    rw [dotAddLeft,dotSmulLeft,hWp,zero_add]
  have hpairD : HasDerivAt (fun t : ℝ => dot (p+t • Z) W) (dot Z W) 0 := by
    rw [hpair]
    simpa using (hasDerivAt_id (0:ℝ)).mul_const (dot Z W)
  have h1 := hDcoeff.hasDerivAt.mul hpairD
  have h1' : HasDerivAt (fun t : ℝ => c t*(R t)⁻¹*dot (p+t • Z) W)
      (phiC hk F v*dot Z W) 0 := by
    convert h1 using 1
    simp [c,hR0,hV0,hWp]
  have hA0 : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) v) (V 0) := by
    rw [hV0]
    exact hA.hasFDerivAt
  have hclm := hA0.comp_hasDerivAt 0 hVd
  have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ Φ (V t) LW)
      (((fderiv ℝ (fderiv ℝ Φ) v) LZ) LW) 0 := by
    simpa using hclm.clm_apply (hasDerivAt_const (0:ℝ) LW)
  have hd := h1'.add h2
  have hHd := (actualAmbientSupportSmooth F x p hx hp hpn).fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)
  have horigclm := (show HasFDerivAt (fderiv ℝ H) (fderiv ℝ (fderiv ℝ H) p) (p+(0:ℝ) • Z) by simpa [H] using hHd.hasFDerivAt).comp_hasDerivAt (0:ℝ) (affineHasDerivAt p Z 0)
  have h0 : HasDerivAt (fun t : ℝ => fderiv ℝ H (p+t • Z) W)
      (supportHessian F x p Z W) 0 := by
    simpa [H,supportHessian] using horigclm.clm_apply (hasDerivAt_const (0:ℝ) W)
  have hnear : ∀ᶠ t : ℝ in nhds 0, p+t • Z≠0 := by
    have hc' : Continuous (fun t : ℝ => p+t • Z) := by fun_prop
    exact hc'.continuousAt.eventually (isOpen_compl_singleton.mem_nhds (by simpa using hpn))
  have hcontV : ContinuousAt (fun t => dot (V t) (V t)) 0 :=
    selfDotContinuous.continuousAt.comp hVd.continuousAt
  have hinterior : ∀ᶠ t : ℝ in nhds 0, dot (V t) (V t)<1 :=
    hcontV.eventually (gt_mem_nhds (by change dot (V 0) (V 0) < 1; rw [hV0]; exact hv))
  have he : (fun t : ℝ => c t*(R t)⁻¹*dot (p+t • Z) W+fderiv ℝ Φ (V t) LW)
      =ᶠ[nhds 0] (fun t => fderiv ℝ H (p+t • Z) W) := by
    filter_upwards [hnear,hinterior] with t ht hi
    have h := actualMixedSupportFirstDerivative hk F hF x (p+t • Z) W hx
      (tangentAffine x p Z hp hZ t) hW ht hi
    change fderiv ℝ H (p+t • Z) W=
      c t*((R t)⁻¹*dot (p+t • Z) W)+fderiv ℝ Φ (V t) LW at h
    rw [h]
    ring
  exact h0.unique (hd.congr_of_eventuallyEq he.symm)

end
end HomogeneousRanders
