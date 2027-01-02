import HomogeneousRanders.MixedCorrectionContinuity

/-!
# Scalar mixed correction forces the actual profile gradient radial

Apply the true D residual to any radial eigenvector of M(sv),
including the center s=0. The actual derivative of the profile
gradient is then determined by its true Hessian matrix Q. Integrate
each perpendicular component along the positive radius segment.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open scoped ContDiff

theorem mixedMOnRay (v : Vec (Fin 3)) (s : ℝ) :
    matrixAct (mixedM (s • v)) v=(1-s^2*dot v v) • v := by
  rw [mixedMatrixMAct,dotSmulLeft,smul_smul]
  funext i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem scalarMixedQOnRay {k : ℕ} (hk : 2≤k) (F : SphereMetric (QIndex k))
    (hF : SpInvariant F) (v : Vec (Fin 3)) (s : ℝ)
    (hvn : v≠0) (hinside : dot (s • v) (s • v)<1)
    (hscalar : ∃ d : ℝ, mixedD hk F (s • v)=d • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    ∃ a : ℝ, matrixAct (phiHess hk F (s • v)) v=a • v := by
  obtain ⟨d,hd⟩ := hscalar
  let c := phiC hk F (s • v)
  let Q := phiHess hk F (s • v)
  let m := 1-s^2*dot v v
  have hc : 0<c := actualMixedCPositive hk F hF (s • v) hinside
  have hres := mixedDResidualApplyActual hk F hF (s • v) v hinside
  dsimp only at hres
  rw [hd,matrixActSmulActual,matrixActOne,matrixActSmulVector,mixedMOnRay,
    matrixActSmulVector,matrixActSmulVector] at hres
  have hres' : (c*d) • v+(c⁻¹+d*m) • matrixAct Q v=0 := by
    change c • (d • v)+c⁻¹ • matrixAct Q v+
      d • (m • matrixAct Q v)=0 at hres
    rw [smul_smul,smul_smul,add_assoc,←add_smul] at hres
    exact hres
  let A : Vec (Fin 3) →ₗ[ℝ] Vec (Fin 3) := {
    toFun := matrixAct Q
    map_add' := matrixActAddActual Q
    map_smul' := matrixActSmulVector Q }
  exact scalarResidualPreservesLine c d m A v (ne_of_gt hc) hvn hres'

theorem phiGradientRayPairingDerivative {k : ℕ}
    (hk : 2≤k) (F : SphereMetric (QIndex k)) (v w : Vec (Fin 3))
    (t : ℝ) (hinside : dot (t • v) (t • v)<1) :
    HasDerivAt (fun s : ℝ => dot (phiGrad hk F (s • v)) w)
      (dot (matrixAct (phiHess hk F (t • v)) v) w) t := by
  let Φ := phiFromSupport hk F
  have hs := (mixedProfileSmoothAt hk F (t • v) hinside).fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)
  have hline : HasDerivAt (fun s : ℝ => s • v) v t := by
    simpa using (hasDerivAt_id t).smul_const v
  have hd := hs.hasFDerivAt.comp_hasDerivAt t hline
  have h := hd.clm_apply (hasDerivAt_const t w)
  have heq : (fun s : ℝ => dot (phiGrad hk F (s • v)) w)=
      (fun s : ℝ => fderiv ℝ Φ (s • v) w) := by
    funext s
    rw [dotSwapActual,←phiGradientPairing hk F]
  rw [heq,phiHessMatrixAction hk F _ _ _ hinside]
  simpa [Φ] using h

theorem actualRadialPhiGradient {k : ℕ} (hk : 2≤k)
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (hscalar : ∀ v : Vec (Fin 3), dot v v<1 →
      ∃ d : ℝ, mixedD hk F v=d • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (v : Vec (Fin 3)) (hv : dot v v<1) (hvn : v≠0) :
    ∃ a : ℝ, phiGrad hk F v-phiGrad hk F 0=a • v := by
  apply gradientRadialFromLineHessian (phiGrad hk F) v hvn
  intro w hw t ht
  have hinside : dot (t • v) (t • v)<1 := by
    rw [dotSmulLeft,dotSmulRight]
    have hnon := roundDotSelfNonneg v
    have hle : t^2≤1 := by nlinarith [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    nlinarith [mul_le_mul_of_nonneg_right hle hnon]
  obtain ⟨a,ha⟩ := scalarMixedQOnRay hk F hF v t hvn hinside (hscalar _ hinside)
  refine ⟨a,?_⟩
  have hd := phiGradientRayPairingDerivative hk F v w t hinside
  rw [ha,dotSmulLeft] at hd
  exact hd

end
end HomogeneousRanders
