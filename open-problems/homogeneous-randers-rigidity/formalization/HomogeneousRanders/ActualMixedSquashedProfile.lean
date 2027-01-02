import HomogeneousRanders.ActualQuaternionicScalarFinalReduction

/-! Exact radial profile equation for the local mixed-flag test.
Under the D scalarity conclusion (which the local curvature
comparison must deliver), the actual radial profile has square
a+τr². The radial and tangential Hessian eigenvalues are obtained
by differentiating actual gradient rays and circle curves, then
the real inverse-Hessian residual is applied to each axis. -/
namespace HomogeneousRanders
set_option autoImplicit false
open scoped ContDiff
noncomputable section
open scoped BigOperators
open Filter Topology Set

def actualCenteredRadialProfile {k : ℕ} (hk : 2≤k) (F : SphereMetric (QIndex k)) (r : ℝ) : ℝ :=
  phiFromSupport hk F (r • localBasis (0:Fin 3))-
    dot (r • localBasis (0:Fin 3)) (phiGrad hk F 0)

def actualCenteredRadialFirst {k : ℕ} (hk : 2≤k) (F : SphereMetric (QIndex k)) (r : ℝ) : ℝ :=
  dot (phiGrad hk F (r • localBasis (0:Fin 3))) (localBasis (0:Fin 3))-
    dot (phiGrad hk F 0) (localBasis (0:Fin 3))

theorem actualRadialAxisInside (r : ℝ) (hr : 0<r) (hr1 : r<1) :
    dot (r • localBasis (0:Fin 3)) (r • localBasis (0:Fin 3))<1 := by
  rw [dotSmulLeft,dotSmulRight,localBasisUnit,mul_one]
  nlinarith

theorem actualCenteredRadialDerivative {k : ℕ} (hk : 2≤k) (F : SphereMetric (QIndex k))
    (r : ℝ) (hr : 0<r) (hr1 : r<1) :
    HasDerivAt (actualCenteredRadialProfile hk F) (actualCenteredRadialFirst hk F r) r := by
  let e := localBasis (0:Fin 3)
  have hF := (mixedProfileSmoothAt hk F (r • e) (actualRadialAxisInside r hr hr1)).differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ=>t • e) e r := by simpa using (hasDerivAt_id r).smul_const e
  have hD := (hF.hasFDerivAt.comp_hasDerivAt r hline).sub ((dotCLM (phiGrad hk F 0)).hasFDerivAt.comp_hasDerivAt r hline)
  convert hD using 1
  · funext t; exact congrArg (fun a => phiFromSupport hk F (t • e) - a) (dotCLM_apply (phiGrad hk F 0) (t • e)).symm
  rw [phiGradientPairing,dotCLM_apply,dotSwapActual e (phiGrad hk F (r • e)),
    dotSwapActual e (phiGrad hk F 0)]
  rfl

theorem actualCenteredRadialSecond {k : ℕ} (hk : 2≤k) (F : SphereMetric (QIndex k))
    (r : ℝ) (hr : 0<r) (hr1 : r<1) :
    HasDerivAt (actualCenteredRadialFirst hk F)
      (dot (matrixAct (phiHess hk F (r • localBasis (0:Fin 3))) (localBasis (0:Fin 3)))
        (localBasis (0:Fin 3))) r := by
  exact (phiGradientRayPairingDerivative hk F _ _ r (actualRadialAxisInside r hr hr1)).sub_const _

theorem actualRadialTangentHessianPair {k : ℕ} (hk : 2≤k) (F : SphereMetric (QIndex k))
    (hF : SpInvariant F)
    (hscalar : ∀ v : Vec (Fin 3),dot v v<1→∃ d : ℝ,mixedD hk F v=d • (1:Matrix (Fin 3) (Fin 3) ℝ))
    (r : ℝ) (hr : 0<r) (hr1 : r<1) :
    dot (matrixAct (phiHess hk F (r • localBasis (0:Fin 3))) (localBasis (1:Fin 3)))
      (localBasis (1:Fin 3))=actualCenteredRadialFirst hk F r/r := by
  let e := localBasis (0:Fin 3)
  let f := localBasis (1:Fin 3)
  let v := r • e
  let w := phiGrad hk F 0
  let c := fun t : ℝ=>(r*Real.cos t) • e+(r*Real.sin t) • f
  have hnorm : ∀ t,dot (c t) (c t)=dot v v := by
    intro t
    unfold c v
    have he : dot e e=1 := localBasisUnit _
    have hf : dot f f=1 := localBasisUnit _
    have hef : dot e f=0 := by simp [e,f,dot,localBasis]
    have hfe : dot f e=0 := by rw [dotSwapActual];exact hef
    rw [dotAddLeft,dotAddRight,dotAddRight,dotSmulLeft,dotSmulRight,he,
      dotSmulLeft,dotSmulRight,hef,dotSmulLeft,dotSmulRight,hfe,
      dotSmulLeft,dotSmulRight,hf,dotSmulLeft,dotSmulRight,he]
    nlinarith [congrArg (fun x=>r^2*x) (Real.sin_sq_add_cos_sq t)]
  have hc0 : c 0=v := by simp [c,v]
  have hcD : HasDerivAt c (r • f) 0 := by
    have h := (((Real.hasDerivAt_cos 0).const_mul r).smul_const e).add
      (((Real.hasDerivAt_sin 0).const_mul r).smul_const f)
    simpa [c] using h
  obtain ⟨a,ha⟩ := radialGradientCoefficientCommon hk F hF hscalar v (actualRadialAxisInside r hr hr1)
  have hψd : actualCenteredRadialFirst hk F r=a*r := by
    unfold actualCenteredRadialFirst
    change dot (phiGrad hk F v) e-dot w e=_
    rw [ha v rfl,dotAddLeft,dotSmulLeft,dotSmulLeft,localBasisUnit,mul_one]
    ring
  have hs := (mixedProfileSmoothAt hk F v (actualRadialAxisInside r hr hr1)).fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)
  have hs' := hs.hasFDerivAt
  rw [←hc0] at hs'
  have hd := hs'.comp_hasDerivAt 0 hcD
  have hd' : HasDerivAt (fun t=>fderiv ℝ (phiFromSupport hk F) (c t) f)
      (fderiv ℝ (fderiv ℝ (phiFromSupport hk F)) v (r • f) f) 0 := by
    simpa [hc0] using hd.clm_apply (hasDerivAt_const (0:ℝ) f)
  have he : (fun t=>fderiv ℝ (phiFromSupport hk F) (c t) f)=
      (fun t=>dot w f+a*dot (c t) f) := by
    funext t
    rw [phiGradientPairing,dotSwapActual,ha (c t) (hnorm t),dotAddLeft,dotSmulLeft]
  rw [he,←phiHessMatrixAction hk F v _ _ (actualRadialAxisInside r hr hr1),matrixActSmulVector,dotSmulLeft] at hd'
  have hdot := (dotCLM f).hasFDerivAt.comp_hasDerivAt 0 hcD
  have hRight := (hdot.const_mul a).const_add (dot w f)
  simp only [Function.comp_def,dotCLM_apply] at hRight
  have hval := hd'.unique hRight
  rw [dotSmulLeft,localBasisUnit,mul_one] at hval
  rw [hψd]
  apply (eq_div_iff hr.ne').mpr
  nlinarith

theorem actualRadialMixedProfileODE {k : ℕ} (hk : 2≤k) (F : SphereMetric (QIndex k))
    (hF : SpInvariant F)
    (hscalar : ∀ v : Vec (Fin 3),dot v v<1→∃ d : ℝ,mixedD hk F v=d • (1:Matrix (Fin 3) (Fin 3) ℝ))
    (r : ℝ) (hr : 0<r) (hr1 : r<1) :
    let ψ := actualCenteredRadialProfile hk F
    let ψd := actualCenteredRadialFirst hk F
    let s := dot (matrixAct (phiHess hk F (r • localBasis (0:Fin 3))) (localBasis (0:Fin 3)))
      (localBasis (0:Fin 3))
    ψ r*s+(ψd r)^2=ψ r*ψd r/r := by
  let e := localBasis (0:Fin 3)
  let f := localBasis (1:Fin 3)
  let v := r • e
  let c := phiC hk F v
  let Q := phiHess hk F v
  let s := dot (matrixAct Q e) e
  let z := actualCenteredRadialFirst hk F r/r
  have hc : 0<c := actualMixedCPositive hk F hF v (actualRadialAxisInside r hr hr1)
  obtain ⟨d,hd⟩ := hscalar v (actualRadialAxisInside r hr hr1)
  have heM : matrixAct (mixedM v) e=(1-r^2) • e := by
    have he := mixedMOnRay e r
    rw [localBasisUnit,mul_one] at he
    exact he
  have hfM : matrixAct (mixedM v) f=f := by
    rw [mixedMatrixMAct]
    have h : dot v f=0 := by unfold v;rw [dotSmulLeft];simp [e,f,dot,localBasis]
    rw [h,zero_smul,sub_zero]
  have h1 := mixedDResidualApplyActual hk F hF v e (actualRadialAxisInside r hr hr1)
  have h2 := mixedDResidualApplyActual hk F hF v f (actualRadialAxisInside r hr hr1)
  dsimp only at h1 h2
  rw [hd,matrixActSmulActual,matrixActOne,matrixActSmulVector,heM,matrixActSmulVector,matrixActSmulVector] at h1
  rw [hd,matrixActSmulActual,matrixActOne,matrixActSmulVector,hfM,matrixActSmulVector] at h2
  have h1' := congrArg (fun a=>dot a e) h1
  have h2' := congrArg (fun a=>dot a f) h2
  simp only [dotAddLeft,dotSmulLeft,show dot e e=1 by rw [localBasisUnit],show dot f f=1 by rw [localBasisUnit],mul_one,show dot (0:Vec (Fin 3)) e=0 by simp [dot],show dot (0:Vec (Fin 3)) f=0 by simp [dot]] at h1' h2'
  have hz : dot (matrixAct Q f) f=z := actualRadialTangentHessianPair hk F hF hscalar r hr hr1
  change c*d+c⁻¹*s+d*((1-r^2)*s)=0 at h1'
  change c*d+c⁻¹*dot (matrixAct Q f) f+d*dot (matrixAct Q f) f=0 at h2'
  rw [hz] at h2'
  have hcross : c*(s-z)+r^2*z*s=0 := by
    have he : c⁻¹*(c*(s-z)+r^2*z*s)=0 := by
      linear_combination (c+z)*h1'-(c+(1-r^2)*s)*h2'
    exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero hc.ne')
  have hcψ : c=actualCenteredRadialProfile hk F r-r*actualCenteredRadialFirst hk F r := by
    unfold c phiC actualCenteredRadialProfile actualCenteredRadialFirst v
    rw [dotSmulLeft,dotSmulLeft,dotSwapActual e (phiGrad hk F (r • e)),
      dotSwapActual e (phiGrad hk F 0)]
    ring
  have hrz : r*z=actualCenteredRadialFirst hk F r := by unfold z;field_simp
  rw [hcψ,radialODEExpansion _ _ s r z hrz] at hcross
  change actualCenteredRadialProfile hk F r*s+(actualCenteredRadialFirst hk F r)^2=
    actualCenteredRadialProfile hk F r*actualCenteredRadialFirst hk F r/r
  unfold z at hcross
  rw [←mul_div_assoc] at hcross
  exact sub_eq_zero.mp hcross

theorem actualSquashedProfileSquare {k : ℕ} (hk : 2≤k) (F : SphereMetric (QIndex k))
    (hF : SpInvariant F)
    (hscalar : ∀ v : Vec (Fin 3),dot v v<1→∃ d : ℝ,mixedD hk F v=d • (1:Matrix (Fin 3) (Fin 3) ℝ)) :
    ∃ a τ : ℝ,∀ r, 0 < r → r < 1 → (actualCenteredRadialProfile hk F r)^2=a+τ*r^2 := by
  let ψ := actualCenteredRadialProfile hk F
  let ψd := actualCenteredRadialFirst hk F
  let τ := ψ (1/2)*ψd (1/2)/(1/2)
  have hD : ∀ r, 0 < r → r < 1 → HasDerivAt (fun t=>ψ t*ψd t/t) 0 r := by
    intro r hr hr1
    exact radialProfileQuotientDerivative ψ ψd r _ hr.ne'
      (actualCenteredRadialDerivative hk F r hr hr1) (actualCenteredRadialSecond hk F r hr hr1)
      (actualRadialMixedProfileODE hk F hF hscalar r hr hr1)
  have hQ : ∀ r, 0 < r → r < 1 → ψ r*ψd r=τ*r := by
    intro r hr hr1
    have h := zeroDerivativeConst01 _ hD r (1/2) hr hr1 (by norm_num) (by norm_num)
    exact (div_eq_iff hr.ne').mp h
  obtain ⟨a,ha⟩ := radialQuadraticInterior ψ τ (fun r hr hr1=>by
    have hd := profileSquareDerivative ψ r _ (actualCenteredRadialDerivative hk F r hr hr1)
    convert hd using 1
    linarith [hQ r hr hr1])
  exact ⟨a,τ,ha⟩

end
end HomogeneousRanders
