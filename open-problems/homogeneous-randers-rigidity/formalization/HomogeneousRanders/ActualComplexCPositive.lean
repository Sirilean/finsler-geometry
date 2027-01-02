import HomogeneousRanders.ActualComplexHamiltonian

namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ContDiff

theorem actual_complex_support_first_derivative {l:ℕ} (hl:2≤l) (special:Bool) (hls:special=true→3≤l)
    (F:SphereMetric (CIndex l)) (hF:ComplexStandardInvariant special F)
    (x p w:Vec (CIndex l)) (hx:OnSphere x) (hp:Tangent x p) (hw:Tangent x w) (hpn:p≠0)
    (hs:|complexMomentumParameter x p|<1):
    let s:=complexMomentumParameter x p
    fderiv ℝ (support F.F x) p w=complexProfileC hl F s*(dot p w/roundLength p)+
      deriv (actualComplexPhi hl F) s*dot w (cVertical x):=by
  have hd:=complexHamiltonian_curve_derivative hl F (fun _=>x) (fun t:ℝ=>p+t • w) 0 0 w
    (hasDerivAt_const 0 x) (affineHasDerivAt p w 0) (by simpa using hpn) (by simpa using hs)
  have hf:=(actualAmbientSupportSmooth F x p hx hp hpn).differentiableAt (by simp)
  have hline:=hf.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) (affineHasDerivAt p w 0) (by simp)
  have he:∀ᶠ t:ℝ in 𝓝 0,p+t • w≠0:=
    (show Continuous (fun t:ℝ=>p+t • w) by fun_prop).continuousAt.eventually_ne (by simpa using hpn)
  have hev:(fun t:ℝ=>complexHamiltonian hl F x (p+t • w))=ᶠ[𝓝 0] fun t=>support F.F x (p+t • w):=
    he.mono fun t ht=>actual_complex_hamiltonian_eq hl special hls F hF x (p+t • w) hx (tangentAffine x p w hp hw t) ht
  have H:=hline.unique (hd.congr_of_eventuallyEq hev.symm)
  have hz : cVertical (0:Vec (CIndex l))=0 := map_zero cVerticalLinear
  simpa [hz,dot] using H

theorem actual_complex_horizontal_hessian {l:ℕ} (hl:2≤l) (special:Bool) (hls:special=true→3≤l)
    (F:SphereMetric (CIndex l)) (hF:ComplexStandardInvariant special F)
    (x p z:Vec (CIndex l)) (hx:OnSphere x) (hp:Tangent x p) (hZ:Tangent x z)
    (hpn:dot p p=1) (hZp:dot p z=0) (hZv:dot z (cVertical x)=0)
    (hs:|complexMomentumParameter x p|<1):
    supportHessian F x p z z=complexProfileC hl F (complexMomentumParameter x p)*dot z z:=by
  let H:=support F.F x
  let s:=complexMomentumParameter x p
  let V:=fun t:ℝ=>complexMomentumParameter x (p+t • z)
  let R:=fun t:ℝ=>roundLength (p+t • z)
  let c:=fun t:ℝ=>complexProfileC hl F (V t)
  have hp0:p≠0:=by intro he;rw [he] at hpn;simp [dot] at hpn
  have hR0:R 0=1:=by simp [R,roundLength,hpn]
  have hV0:V 0=s:=by simp [V,s]
  have hR:HasDerivAt R 0 0:=by simpa [R,hZp] using roundLengthDirectionalDerivative p z hp0
  have hV:DifferentiableAt ℝ V 0:=by
    unfold V complexMomentumParameter
    exact ((show DifferentiableAt ℝ (fun t:ℝ=>dot (p+t • z) (cVertical x)) 0 by unfold dot;fun_prop).div hR.differentiableAt (by change R 0≠0; rw [hR0];norm_num))
  have hφ:=actual_complex_profile_smooth hl F s hs
  have hc:DifferentiableAt ℝ c 0:=by
    unfold c complexProfileC
    have h1:DifferentiableAt ℝ (actualComplexPhi hl F) (V 0):=by rw [hV0];exact hφ.differentiableAt (by simp)
    have h2:DifferentiableAt ℝ (deriv (actualComplexPhi hl F)) (V 0):=by rw [hV0];exact ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))).differentiableAt (by simp)
    exact (h1.comp 0 hV).sub (hV.mul (h2.comp 0 hV))
  have hcoef:DifferentiableAt ℝ (fun t=>c t/R t) 0:=hc.div hR.differentiableAt (by rw [hR0];norm_num)
  have hPair:(fun t:ℝ=>dot (p+t • z) z)=(fun t=>t*dot z z):=by funext t;rw [dotAddLeft,dotSmulLeft,hZp,zero_add]
  have hPairD:HasDerivAt (fun t:ℝ=>dot (p+t • z) z) (dot z z) 0:=by
    rw [hPair];simpa using (hasDerivAt_id (0:ℝ)).mul_const (dot z z)
  have hd:HasDerivAt (fun t:ℝ=>c t*(dot (p+t • z) z/R t)) (complexProfileC hl F s*dot z z) 0:=by
    convert hcoef.hasDerivAt.mul hPairD using 1
    · funext t;rw [Pi.mul_apply];ring
    · simp [c,hV0,hR0,hZp]
  have hHd:=(actualAmbientSupportSmooth F x p hx hp hp0).fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)
  have h0:HasDerivAt (fun t:ℝ=>fderiv ℝ H (p+t • z) z) (supportHessian F x p z z) 0:=by
    simpa [H,supportHessian] using (hHd.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) (affineHasDerivAt p z 0) (by simp)).clm_apply (hasDerivAt_const 0 z)
  have hn:∀ᶠ t:ℝ in 𝓝 0,p+t • z≠0:=
    (show Continuous (fun t:ℝ=>p+t • z) by fun_prop).continuousAt.eventually_ne (by simpa using hp0)
  have hi:∀ᶠ t:ℝ in 𝓝 0,|V t|<1:=hV.continuousAt.abs.eventually_lt continuousAt_const (by rwa [hV0])
  have he:(fun t:ℝ=>c t*(dot (p+t • z) z/R t))=ᶠ[𝓝 0] (fun t=>fderiv ℝ H (p+t • z) z):=by
    filter_upwards [hn,hi] with t ht hs'
    have H':=actual_complex_support_first_derivative hl special hls F hF x (p+t • z) z hx
      (tangentAffine x p z hp hZ t) hZ ht hs'
    change fderiv ℝ H (p+t • z) z=_ at H'
    rw [hZv,mul_zero,add_zero] at H'
    exact H'.symm
  exact h0.unique (hd.congr_of_eventuallyEq he.symm)

theorem actual_complex_c_positive {l:ℕ} (hl:2≤l) (special:Bool) (hls:special=true→3≤l)
    (F:SphereMetric (CIndex l)) (hF:ComplexStandardInvariant special F) (s:ℝ) (hs:|s|<1):
    0<complexProfileC hl F s:=by
  let x:=complexBaseX hl
  let e:=complexBaseE hl
  let p:=complexProfileRepresentative hl s
  let z:=cVertical e
  obtain ⟨hx,he,hxe,hJe⟩:=complex_base_pair hl
  obtain ⟨hp,hpU,hpV⟩:=complex_profile_representative hl s hs.le
  have hZ:Tangent x z:=by
    change dot x (cVertical e)=0
    rw [dotSwapActual x (cVertical e),cVertical_skew,dotSwapActual e (cVertical x),hJe,neg_zero]
  have hZU:dot z z=1:=by unfold z;rw [cVertical_preserves_dot,he]
  have hZv:dot z (cVertical x)=0:=by unfold z;rw [cVertical_preserves_dot,dotSwapActual e x];exact hxe
  have hZp:dot p z=0:=by
    unfold p complexProfileRepresentative
    rw [dotAddLeft,dotSmulLeft,dotSmulLeft,dotSwapActual (cVertical x) z,hZv,cVertical_orthogonal,mul_zero,mul_zero,add_zero]
  have hZn:z≠0:=by intro H;rw [H] at hZU;simp [dot] at hZU
  have hv:complexMomentumParameter x p=s:=by unfold complexMomentumParameter;rw [hpV,roundLength,hpU,Real.sqrt_one,div_one]
  have hpos:=actualSupportHessianNormalPositive F x p z hx hp hpU hZ hZp hZn
  rw [actual_complex_horizontal_hessian hl special hls F hF x p z hx hp hZ hpU hZp hZv (by rwa [hv]),hv,hZU,mul_one] at hpos
  exact hpos

end
end HomogeneousRanders
