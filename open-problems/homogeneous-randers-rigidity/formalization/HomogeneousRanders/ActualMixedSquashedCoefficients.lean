import HomogeneousRanders.ActualMixedUnitFlagAlgebra

/-! The two coefficients in the actual Gram formula, at any
strictly positive interior radius. Differentiate the already
proved closed support, not an assumed radial differential. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set

theorem actualSquashedAxisCoefficients {k : ℕ} (hk : 2≤k)
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (hscalar : ∀ v : Vec (Fin 3),dot v v<1→∃ d : ℝ,mixedD hk F v=d • (1:Matrix (Fin 3) (Fin 3) ℝ))
    (a τ : ℝ) (ha : 0<a) (haτ : 0<a+τ)
    (hφ : ∀ v : Vec (Fin 3),dot v v≤1→
      phiFromSupport hk F v=Real.sqrt (a+τ*dot v v)+dot (phiGrad hk F 0) v)
    (r : ℝ) (hr : 0<r) (hr1 : r<1) :
    let ψ := Real.sqrt (a+τ*r^2)
    let v := r • localBasis (0:Fin 3)
    phiC hk F v=a/ψ ∧ mixedD hk F v=(-τ*ψ/(a*(a+τ))) • (1:Matrix (Fin 3) (Fin 3) ℝ) := by
  let e := localBasis (0:Fin 3)
  let f := localBasis (1:Fin 3)
  let v := r • e
  let ψ := Real.sqrt (a+τ*r^2)
  have hpos : 0<a+τ*r^2 := by
    have hm : 0<1-r^2 := by nlinarith
    calc
      0<a*(1-r^2)+(a+τ)*r^2 := add_pos_of_pos_of_nonneg
        (mul_pos ha hm) (mul_nonneg haτ.le (sq_nonneg r))
      _=_ := by ring
  have hψ : 0<ψ := Real.sqrt_pos.mpr hpos
  have hψ2 : ψ^2=a+τ*r^2 := Real.sq_sqrt hpos.le
  have hv : dot v v<1 := actualRadialAxisInside r hr hr1
  have hnear : ∀ᶠ t : ℝ in nhds r,t∈Ioo 0 1 := Ioo_mem_nhds hr hr1
  have heq : actualCenteredRadialProfile hk F=ᶠ[nhds r]
      (fun t=>Real.sqrt (a+τ*t^2)) := by
    filter_upwards [hnear] with t ht
    have hh := hφ (t • e) (actualRadialAxisInside t ht.1 ht.2).le
    unfold actualCenteredRadialProfile
    change phiFromSupport hk F (t • e)-dot (t • e) (phiGrad hk F 0)=_
    rw [hh,dotSwapActual (phiGrad hk F 0),dotSmulLeft,dotSmulRight,localBasisUnit,mul_one]
    ring
  have hd : HasDerivAt (fun t : ℝ=>Real.sqrt (a+τ*t^2)) (τ*r/ψ) r := by
    have hh : HasDerivAt (fun t : ℝ => a+τ*t^2) (2*τ*r) r := by
      convert (((hasDerivAt_id r).pow 2).const_mul τ).const_add a using 1
      simp only [id_eq]; ring
    have he : (2*τ*r)/(2*ψ)=τ*r/ψ := by field_simp [hψ.ne']
    rw [←he]
    exact hh.sqrt hpos.ne'
  have hfirst : actualCenteredRadialFirst hk F r=τ*r/ψ :=
    (actualCenteredRadialDerivative hk F r hr hr1).unique (hd.congr_of_eventuallyEq heq)
  have hval : actualCenteredRadialProfile hk F r=ψ := heq.eq_of_nhds
  have hcψ : phiC hk F v=actualCenteredRadialProfile hk F r-r*actualCenteredRadialFirst hk F r := by
    unfold v phiC actualCenteredRadialProfile actualCenteredRadialFirst
    rw [dotSmulLeft,dotSmulLeft,dotSwapActual e (phiGrad hk F (r • e)),dotSwapActual e (phiGrad hk F 0)]
    ring
  have hc : phiC hk F v=a/ψ := by
    rw [hcψ,hval,hfirst]
    field_simp [hψ.ne']
    nlinarith
  have hz := actualRadialTangentHessianPair hk F hF hscalar r hr hr1
  change dot (matrixAct (phiHess hk F v) f) f=actualCenteredRadialFirst hk F r/r at hz
  rw [hfirst] at hz
  have hz' : dot (matrixAct (phiHess hk F v) f) f=τ/ψ := by
    rw [hz];field_simp [hr.ne',hψ.ne']
  obtain ⟨d,hd⟩ := hscalar v hv
  have hfM : matrixAct (mixedM v) f=f := by
    rw [mixedMatrixMAct]
    have hh : dot v f=0 := by unfold v;rw [dotSmulLeft];simp [e,f,dot,localBasis]
    rw [hh,zero_smul,sub_zero]
  have h := mixedDResidualApplyActual hk F hF v f hv
  dsimp only at h
  rw [hd,matrixActSmulActual,matrixActOne,matrixActSmulVector,hfM,matrixActSmulVector] at h
  have hh := congrArg (fun z=>dot z f) h
  simp only [dotAddLeft,dotSmulLeft,show dot f f=1 by rw [localBasisUnit],mul_one,show dot (0:Vec (Fin 3)) f=0 by simp [dot]] at hh
  change phiC hk F v*d+(phiC hk F v)⁻¹*dot (matrixAct (phiHess hk F v) f) f+
    d*dot (matrixAct (phiHess hk F v) f) f=0 at hh
  rw [hz',hc] at hh
  have hd' : d= -τ*ψ/(a*(a+τ)) := by
    apply (eq_div_iff (mul_ne_zero ha.ne' haτ.ne')).mpr
    field_simp [ha.ne',hψ.ne'] at hh
    nlinarith
  exact ⟨hc,hd.trans (by rw [hd'])⟩

theorem actualSquashedCurvatureSubstitution (a τ r ψ c d : ℝ)
    (ha : 0<a) (haτ : 0<a+τ) (hψ : 0<ψ) (hψ2 : ψ^2=a+τ*r^2)
    (hc : c=a/ψ) (hd : d= -τ*ψ/(a*(a+τ))) :
    c^2*(1-3*c*d*(1-r^2))=
      a^2/(a+τ*r^2)*(1+3*τ*(1-r^2)/(a+τ)) := by
  rw [hc,hd,←hψ2]
  field_simp [ha.ne',haτ.ne',hψ.ne']; ring

end
end HomogeneousRanders
