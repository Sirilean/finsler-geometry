import HomogeneousRanders.PrimalHessianScale

/-!
# Dual energy Hessian decomposition

At an actual maximizing velocity y, D²(H²/2)(u,w) equals
<y,u><y,w>+H D²H(u,w). The identity follows from differentiation
of the actual support, not a presumed inverse formula.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

theorem supportDerivativeAtActualInverse {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x : Vec ι) (hx : OnSphere x)
    (p : tangentSubmodule x) (hp : p.val≠0) (u : Vec ι) :
    fderiv ℝ (support F.F x) p.val u =
      dot u ((support F.F x p.val)⁻¹ • (actualIntrinsicInverse F x hx p).val) := by
  let y := (support F.F x p.val)⁻¹ • (actualIntrinsicInverse F x hx p).val
  have hs := actualInverseNormalizedMaximizer F x hx p hp
  have hd := (actualAmbientSupportSmooth F x p.val hx p.property hp).differentiableAt (by simp)
  exact supportDifferentialAtActualMax F x p.val y hx p.property hp
    hs.1 hs.2.1.le hs.2.2 hd u

theorem supportEnergyFirstDerivative {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p : Vec ι) (hx : OnSphere x) (hp : Tangent x p) (hpn : p≠0) :
    fderiv ℝ (dualEnergy F x) p=
      (support F.F x p) • fderiv ℝ (support F.F x) p := by
  have hd := (actualAmbientSupportSmooth F x p hx hp hpn).differentiableAt (by simp)
  have hE := (hd.hasFDerivAt.pow 2).mul_const (2:ℝ)⁻¹
  unfold dualEnergy
  simp only [div_eq_mul_inv]
  convert hE.fderiv using 1
  apply ContinuousLinearMap.ext;intro a
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem actualDualEnergyHessianSplit {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p u w : Vec ι)
    (hx : OnSphere x) (hp : Tangent x p) (hpn : p≠0)
    (hu : Tangent x u) :
    ((fderiv ℝ (fderiv ℝ (dualEnergy F x)) p) u) w =
      (fderiv ℝ (support F.F x) p u)*(fderiv ℝ (support F.F x) p w)+
      support F.F x p*supportHessian F x p u w := by
  let H := support F.F x
  let E := dualEnergy F x
  have hS := actualAmbientSupportSmooth F x p hx hp hpn
  have hD := hS.fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)
  have hL := affineHasDerivAt p u 0
  have h1D := (show HasFDerivAt H (fderiv ℝ H p) (p+(0:ℝ) • u) by simpa [H] using (hS.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt (0:ℝ) hL
  have h1 : HasDerivAt (fun t : ℝ => H (p+t • u))
    (fderiv ℝ H p u) 0 := by simpa [H] using h1D
  have hDclm := (show HasFDerivAt (fderiv ℝ H) (fderiv ℝ (fderiv ℝ H) p) (p+(0:ℝ) • u) by simpa [H] using hD.hasFDerivAt).comp_hasDerivAt (0:ℝ) hL
  have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ H (p+t • u) w)
      (supportHessian F x p u w) 0 := by
    simpa [H,supportHessian] using hDclm.clm_apply (hasDerivAt_const (0:ℝ) w)
  have hd := h1.mul h2
  have hEs : ContDiffAt ℝ ∞ E p := (hS.pow 2).div_const 2
  have hEd := hEs.fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)
  have hEclm := (show HasFDerivAt (fderiv ℝ E) (fderiv ℝ (fderiv ℝ E) p) (p+(0:ℝ) • u) by simpa using hEd.hasFDerivAt).comp_hasDerivAt (0:ℝ) hL
  have he0 : HasDerivAt (fun t : ℝ => fderiv ℝ E (p+t • u) w)
      (((fderiv ℝ (fderiv ℝ E) p) u) w) 0 := by
    simpa using hEclm.clm_apply (hasDerivAt_const (0:ℝ) w)
  have hn : ∀ᶠ t : ℝ in nhds 0, p+t • u≠0 := by
    have hc : Continuous (fun t : ℝ => p+t • u) := by fun_prop
    exact hc.continuousAt.eventually (isOpen_compl_singleton.mem_nhds (by simpa using hpn))
  have he : (fun t : ℝ => H (p+t • u)*fderiv ℝ H (p+t • u) w)
      =ᶠ[nhds 0] (fun t => fderiv ℝ E (p+t • u) w) := by
    filter_upwards [hn] with t ht
    change support F.F x (p+t • u)*fderiv ℝ (support F.F x) (p+t • u) w=_
    unfold E
    rw [supportEnergyFirstDerivative F x (p+t • u) hx (tangentAffine x p u hp hu t) ht]
    rfl
  have hdi : HasDerivAt (fun t : ℝ => fderiv ℝ E (p+t • u) w)
      (fderiv ℝ H p u * fderiv ℝ H p w+H p*supportHessian F x p u w) 0 := by
    have h := hd.congr_of_eventuallyEq he.symm
    simpa using h
  exact he0.unique hdi

theorem supportHessianSymmetricActual {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p u w : Vec ι)
    (hx : OnSphere x) (hp : Tangent x p) (hpn : p≠0) :
    supportHessian F x p u w=supportHessian F x p w u := by
  exact (actualAmbientSupportSmooth F x p hx hp hpn).isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤)) u w

end
end HomogeneousRanders
