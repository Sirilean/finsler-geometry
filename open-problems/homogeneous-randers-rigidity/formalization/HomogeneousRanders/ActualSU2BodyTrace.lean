import HomogeneousRanders.ActualSU2BodyHessian
import HomogeneousRanders.SU2CylinderHamiltonian

/-! The coordinate trace formula for the actual support Hessian:
tr B = h_{θθ}/(1-z²) + ((1-z²) h_z)_z + 2h.
This is the exact spherical Laplacian calculation used by the
paper; no integral identity or area invariance is assumed here. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

def su2BodyThetaSecond (θ z : ℝ) : Vec (Fin 3) :=
  fun i => if i.val=0 then -Real.sqrt (1-z^2)*Real.cos θ
    else if i.val=1 then -Real.sqrt (1-z^2)*Real.sin θ else 0

def su2BodyHeightSecond (θ z : ℝ) : Vec (Fin 3) :=
  fun i => if i.val=0 then -(Real.sqrt (1-z^2))⁻¹ ^ 3*Real.cos θ
    else if i.val=1 then -(Real.sqrt (1-z^2))⁻¹ ^ 3*Real.sin θ else 0

theorem su2BodyThetaSecondDerivative (θ z : ℝ) :
    HasDerivAt (fun t => su2BodyTheta t z) (su2BodyThetaSecond θ z) θ := by
  apply hasDerivAt_pi.2
  intro i
  fin_cases i
  · simpa [su2BodyTheta,su2BodyThetaSecond] using
      (Real.hasDerivAt_sin θ).const_mul (-Real.sqrt (1-z^2))
  · simpa [su2BodyTheta,su2BodyThetaSecond,neg_mul,mul_neg] using
      (Real.hasDerivAt_cos θ).const_mul (Real.sqrt (1-z^2))
  · exact hasDerivAt_const θ (0:ℝ)

theorem su2BodyHeightSecondDerivative (θ z : ℝ) (hz : -1<z) (hz' : z<1) :
    HasDerivAt (fun t => su2BodyHeight θ t) (su2BodyHeightSecond θ z) z := by
  let r := Real.sqrt (1-z^2)
  have hp : 0<1-z^2 := by nlinarith
  have hr : 0<r := Real.sqrt_pos.mpr hp
  have hr2 : r^2=1-z^2 := Real.sq_sqrt hp.le
  have hrs := ((hasDerivAt_const z (1:ℝ)).sub ((hasDerivAt_id z).pow 2)).sqrt (ne_of_gt hp)
  have hrd : HasDerivAt (fun t => Real.sqrt (1-t^2)) (-z/r) z := by
    convert hrs using 1
    simp only [Pi.sub_apply,Pi.pow_apply,id_eq]
    unfold r at hr ⊢
    field_simp [ne_of_gt hr]
    ring
  have hrat := ((hasDerivAt_id z).neg).div hrd (ne_of_gt hr)
  have hrat' : HasDerivAt (fun t => -t/Real.sqrt (1-t^2)) (-(r⁻¹)^3) z := by
    convert hrat using 1
    simp only [Pi.neg_apply,id_eq]
    unfold r at hr hr2 ⊢
    field_simp [ne_of_gt hr]
    nlinarith
  apply hasDerivAt_pi.2
  intro i
  fin_cases i
  · simpa [su2BodyHeight,su2BodyHeightSecond,r] using hrat'.mul_const (Real.cos θ)
  · simpa [su2BodyHeight,su2BodyHeightSecond,r] using hrat'.mul_const (Real.sin θ)
  · exact hasDerivAt_const z (1:ℝ)

theorem su2BodyCylinderLaplaceDirection (θ z : ℝ) (hz : -1<z) (hz' : z<1) :
    let r := Real.sqrt (1-z^2)
    (r^2)⁻¹ • su2BodyThetaSecond θ z+r^2 • su2BodyHeightSecond θ z-
      (2*z) • su2BodyHeight θ z=(-2:ℝ) • bodyDirection θ z := by
  let r := Real.sqrt (1-z^2)
  have hr : 0<r := Real.sqrt_pos.mpr (by nlinarith)
  have hr2 : r^2=1-z^2 := Real.sq_sqrt (by nlinarith)
  dsimp only
  funext i
  fin_cases i <;> simp [su2BodyThetaSecond,su2BodyHeightSecond,su2BodyHeight,
    bodyDirection,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul] <;>
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (show 0<1-z^2 by nlinarith))] <;> nlinarith [congrArg (fun q => q*Real.cos θ) hr2,
      congrArg (fun q => q*Real.sin θ) hr2]

theorem su2BodySupportGradientPairRadial (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (v : Vec (Fin 3)) (hv : dot v v=1) :
    dot (su2BodyGrad F v) v=bodySupport F v := by
  let x := baseX (by decide : 1≤1)
  let A := su2BodyRightLinear x
  have hx : OnSphere x := quaternionicBaseXUnit _
  have hvne : v≠0 := by intro h; rw [h] at hv; simp [dot] at hv
  have hp := su2RightLinearTangent x hx v
  have hpn := su2RightLinearNonzero x hx v hvne
  have hh : ∀ t : ℝ, 0<t → bodySupport F (t • v)=t*bodySupport F v := by
    intro t ht
    rw [←actualBodyRightSupportIdentity F hF x hx (t • v),←actualBodyRightSupportIdentity F hF x hx v]
    change support F.F x (A (t • v))=t*support F.F x (A v)
    rw [map_smul]
    exact supportHomogeneousPositive F x (A v) t ht hx hp hpn
  have hs := (actualSU2BodySupportSmooth F v hv).differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ => t • v) v 1 := by
    simpa using (hasDerivAt_id (1:ℝ)).smul_const v
  have hd := (show DifferentiableAt ℝ (bodySupport F) ((1:ℝ) • v) by simpa using hs).hasFDerivAt.comp_hasDerivAt 1 hline
  have hd' : HasDerivAt (fun t : ℝ => bodySupport F (t • v))
      (fderiv ℝ (bodySupport F) v v) 1 := by
    simpa using hd
  have he : (fun t : ℝ => t*bodySupport F v)=ᶠ[nhds 1]
      (fun t : ℝ => bodySupport F (t • v)) := by
    filter_upwards [lt_mem_nhds (show (0:ℝ)<1 by norm_num)] with t ht
    exact (hh t ht).symm
  have h1 := ((hasDerivAt_id (1:ℝ)).mul_const (bodySupport F v)).congr_of_eventuallyEq he.symm
  rw [su2BodyGrad,roundGradientPairing]
  simpa using hd'.unique h1

theorem su2CylinderSecondTheta (F : SphereMetric (QIndex 1))
    (θ z : ℝ) (hz : -1<z) (hz' : z<1) :
    deriv (fun t => su2CylinderDTheta F t z) θ=
      su2BodyHessian F (bodyDirection θ z) (su2BodyTheta θ z) (su2BodyTheta θ z)+
      dot (su2BodyGrad F (bodyDirection θ z)) (su2BodyThetaSecond θ z) := by
  let n := bodyDirection θ z
  have hs := ((actualSU2BodySupportSmooth F n (su2BodyDirectionUnit θ z hz hz')).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hd := hs.hasFDerivAt.comp_hasDerivAt θ (su2BodyThetaDerivative θ z)
  have h := hd.clm_apply (su2BodyThetaSecondDerivative θ z)
  have he : (fun t => fderiv ℝ (bodySupport F) (bodyDirection t z) (su2BodyTheta t z))=
      (fun t => su2CylinderDTheta F t z) := by
    funext t
    have hp := (su2CylinderPartialReadouts F t z hz hz').1
    rw [hp,su2BodySphericalGrad,dotSubLeft,dotSmulLeft,(su2BodyCylinderBasis t z hz hz').1,
      mul_zero,sub_zero,su2BodyGrad,roundGradientPairing]
  simp only [Function.comp_apply] at h
  rw [he] at h
  rw [h.deriv,su2BodyGrad,roundGradientPairing]
  rfl

theorem su2CylinderSecondHeight (F : SphereMetric (QIndex 1))
    (θ z : ℝ) (hz : -1<z) (hz' : z<1) :
    deriv (fun t => su2CylinderDHeight F θ t) z=
      su2BodyHessian F (bodyDirection θ z) (su2BodyHeight θ z) (su2BodyHeight θ z)+
      dot (su2BodyGrad F (bodyDirection θ z)) (su2BodyHeightSecond θ z) := by
  let n := bodyDirection θ z
  have hs := ((actualSU2BodySupportSmooth F n (su2BodyDirectionUnit θ z hz hz')).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hd := hs.hasFDerivAt.comp_hasDerivAt z (su2BodyHeightDerivative θ z hz hz')
  have h := hd.clm_apply (su2BodyHeightSecondDerivative θ z hz hz')
  have he : (fun t => fderiv ℝ (bodySupport F) (bodyDirection θ t) (su2BodyHeight θ t))=ᶠ[nhds z]
      (fun t => su2CylinderDHeight F θ t) := by
    filter_upwards [lt_mem_nhds hz,gt_mem_nhds hz'] with t ht ht'
    have hp := (su2CylinderPartialReadouts F θ t ht ht').2
    rw [hp,su2BodySphericalGrad,dotSubLeft,dotSmulLeft,(su2BodyCylinderBasis θ t ht ht').2.1,
      mul_zero,sub_zero,su2BodyGrad,roundGradientPairing]
  rw [(h.congr_of_eventuallyEq he.symm).deriv,su2BodyGrad,roundGradientPairing]
  rfl

theorem actualSU2BodyTraceIdentity (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (θ z : ℝ) (hz : -1<z) (hz' : z<1) :
    let n := bodyDirection θ z
    let r := Real.sqrt (1-z^2)
    (r^2)⁻¹*su2BodyHessian F n (su2BodyTheta θ z) (su2BodyTheta θ z)+
      r^2*su2BodyHessian F n (su2BodyHeight θ z) (su2BodyHeight θ z)=
    (r^2)⁻¹*deriv (fun t => su2CylinderDTheta F t z) θ+
       r^2*deriv (fun t => su2CylinderDHeight F θ t) z-
       2*z*su2CylinderDHeight F θ z+2*bodySupport F n := by
  dsimp only
  rw [su2CylinderSecondTheta F θ z hz hz',su2CylinderSecondHeight F θ z hz hz']
  rw [(su2CylinderPartialReadouts F θ z hz hz').2,su2BodySphericalGrad,dotSubLeft,dotSmulLeft,
    (su2BodyCylinderBasis θ z hz hz').2.1,mul_zero,sub_zero]
  have h := congrArg (dot (su2BodyGrad F (bodyDirection θ z)))
    (su2BodyCylinderLaplaceDirection θ z hz hz')
  simp only [dotSubRight,dotAddRight,dotSmulRight,
    su2BodySupportGradientPairRadial F hF _ (su2BodyDirectionUnit θ z hz hz')] at h
  linarith

end
end HomogeneousRanders
