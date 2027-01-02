import HomogeneousRanders.ActualSU2BodyTrace
import HomogeneousRanders.ActualSU2CylinderVector

/-! Equality of the actual transverse Hessian forces the differential
of the actual homogeneous support gradient to act by a scalar on
the tangent plane. No gradient field is independently stipulated. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

def su2BodyGradientDifferential (F : SphereMetric (QIndex 1)) (n : Vec (Fin 3)) :
    Vec (Fin 3) →L[ℝ] Vec (Fin 3) :=
  (roundGradientLinear (ι:=Fin 3)).toContinuousLinearMap.comp
    (fderiv ℝ (fderiv ℝ (bodySupport F)) n)

theorem actualSU2GradientDifferential (F : SphereMetric (QIndex 1))
    (n : Vec (Fin 3)) (hn : dot n n=1) :
    HasFDerivAt (su2BodyGrad F) (su2BodyGradientDifferential F n) n := by
  have hs := ((actualSU2BodySupportSmooth F n hn).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  exact (roundGradientLinear (ι:=Fin 3)).toContinuousLinearMap.hasFDerivAt.comp n hs.hasFDerivAt

theorem actualSU2GradientDifferentialPair (F : SphereMetric (QIndex 1))
    (n u v : Vec (Fin 3)) :
    dot (su2BodyGradientDifferential F n u) v=su2BodyHessian F n u v := by
  unfold su2BodyGradientDifferential su2BodyHessian
  exact roundGradientPairing _ _

theorem actualSU2BodyHessianSymmetric (F : SphereMetric (QIndex 1))
    (n u v : Vec (Fin 3)) (hn : dot n n=1) :
    su2BodyHessian F n u v=su2BodyHessian F n v u := by
  have hs : ContDiffAt ℝ 2 (bodySupport F) n :=
    (actualSU2BodySupportSmooth F n hn).of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))
  exact hs.isSymmSndFDerivAt (by simp) u v

theorem actualSU2ScalarGradientTangent (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (n u : Vec (Fin 3)) (hn : dot n n=1)
    (hu : dot n u=0) (c : ℝ)
    (hB : ∀ a b : Vec (Fin 3), dot n a=0 → dot n b=0 →
       su2BodyHessian F n a b=c*dot a b) :
    su2BodyGradientDifferential F n u=c • u := by
  have hnne : n≠0 := by intro h; rw [h] at hn; simp [dot] at hn
  apply dotPairingExtensional
  intro v
  let w := v-(dot n v) • n
  have hw : dot n w=0 := by
    simp [w,dotSubRight,dotSmulRight,hn]
  have hdecomp : v=w+(dot n v) • n := by simp [w]
  have hrad : dot (su2BodyGradientDifferential F n u) n=0 := by
    rw [actualSU2GradientDifferentialPair,actualSU2BodyHessianSymmetric F n u n hn,
      actualSU2BodyHessianRadial F hF n u hnne]
  have hun : dot u n=0 := by rwa [dotSwapActual]
  have hpair := hB u w hu hw
  rw [←actualSU2GradientDifferentialPair] at hpair
  rw [hdecomp,dotAddRight,dotSmulRight,hrad,mul_zero,add_zero,hpair,
    dotSmulLeft,dotAddRight,dotSmulRight,hun,mul_zero,add_zero]

def su2CylinderHessianScalar (F : SphereMetric (QIndex 1)) (θ z : ℝ) : ℝ :=
  su2BodyHessian F (bodyDirection θ z) (su2BodyTheta θ z) (su2BodyTheta θ z)/(1-z^2)

theorem actualSU2CylinderHessianScalarUnique (F : SphereMetric (QIndex 1))
    (θ z c : ℝ) (hz : -1<z) (hz' : z<1)
    (hB : ∀ a b : Vec (Fin 3), dot (bodyDirection θ z) a=0 →
      dot (bodyDirection θ z) b=0 →
      su2BodyHessian F (bodyDirection θ z) a b=c*dot a b) :
    su2CylinderHessianScalar F θ z=c := by
  obtain ⟨hu,_,_,huu,_,_,_⟩ := su2BodyCylinderBasis θ z hz hz'
  unfold su2CylinderHessianScalar
  rw [hB _ _ hu hu,huu,Real.sq_sqrt (by nlinarith : 0≤1-z^2)]
  field_simp [show 1-z^2≠0 by nlinarith]

theorem actualSU2CylinderScalarGradientRates (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (θ z : ℝ) (hz : -1<z) (hz' : z<1)
    (hB : ∃ c : ℝ, ∀ a b : Vec (Fin 3), dot (bodyDirection θ z) a=0 →
      dot (bodyDirection θ z) b=0 →
      su2BodyHessian F (bodyDirection θ z) a b=c*dot a b) :
    HasDerivAt (fun r => su2BodyGrad F (bodyDirection r z))
      (su2CylinderHessianScalar F θ z • su2BodyTheta θ z) θ ∧
    HasDerivAt (fun r => su2BodyGrad F (bodyDirection θ r))
      (su2CylinderHessianScalar F θ z • su2BodyHeight θ z) z := by
  obtain ⟨c,h⟩ := hB
  have hn := su2BodyDirectionUnit θ z hz hz'
  obtain ⟨hu,hw,_,_,_,_,_⟩ := su2BodyCylinderBasis θ z hz hz'
  rw [actualSU2CylinderHessianScalarUnique F θ z c hz hz' h]
  constructor
  · have hd := (actualSU2GradientDifferential F _ hn).comp_hasDerivAt θ
      (su2BodyThetaDerivative θ z)
    rwa [actualSU2ScalarGradientTangent F hF _ _ hn hu c h] at hd
  · have hd := (actualSU2GradientDifferential F _ hn).comp_hasDerivAt z
      (su2BodyHeightDerivative θ z hz hz')
    rwa [actualSU2ScalarGradientTangent F hF _ _ hn hw c h] at hd

end
end HomogeneousRanders
