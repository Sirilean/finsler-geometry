import HomogeneousRanders.ActualComplexCPositive

namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped ContDiff

theorem actual_complex_norm_curve_derivative {l:ℕ} (hl:2≤l) (special:Bool) (hls:special=true→3≤l)
    (F:SphereMetric (CIndex l)) (hF:ComplexStandardInvariant special F)
    (X Y:ℝ→Vec (CIndex l)) (t:ℝ) (xd yd:Vec (CIndex l))
    (hX:HasDerivAt X xd t) (hY:HasDerivAt Y yd t)
    (hx:OnSphere (X t)) (hy:Tangent (X t) (Y t)) (hu:F.F (X t) (Y t)=1)
    (hs:|complexMomentumParameter (X t) (primalMomentum F (X t) (Y t))|<1)
    (hnear:∀ᶠ r in 𝓝 t,OnSphere (X r) ∧ Tangent (X r) (Y r)):
    let p:=primalMomentum F (X t) (Y t)
    let b:=deriv (actualComplexPhi hl F) (complexMomentumParameter (X t) p)
    HasDerivAt (fun r=>F.F (X r) (Y r)) (dot p (yd-b • cVertical xd)) t:=by
  let a:=fun r=>F.F (X r) (Y r)
  let u:=fun r=>(a r)⁻¹ • Y r
  let P:=fun r=>primalMomentum F (X r) (u r)
  let p:=primalMomentum F (X t) (Y t)
  have hyn:Y t≠0:=by intro h;rw [h,F.zero _ hx] at hu;norm_num at hu
  have haDiff: DifferentiableAt ℝ a t:=
    ((F.smoothSlit.contDiffAt (slitAmbientOpen.mem_nhds (tangentSlitMember _ _ hx hy hyn))).differentiableAt (by simp)).comp (g := Function.uncurry F.F) (f := fun r => (X r,Y r)) t (hX.differentiableAt.prodMk hY.differentiableAt)
  have ha:HasDerivAt a (deriv a t) t:=haDiff.hasDerivAt
  have hu0:u t=Y t:=by simp [u,a,hu]
  have hP0:P t=p:=by unfold P;rw [hu0]
  have hud:DifferentiableAt ℝ u t:=(haDiff.inv (by simp [a,hu])).smul hY.differentiableAt
  have hPd:DifferentiableAt ℝ P t:=by
    unfold P
    exact ((actualMomentumJointSmooth F (X t) (u t) hx (by rwa [hu0]) (by rwa [hu0])).differentiableAt (by simp)).comp t (hX.differentiableAt.prodMk hud)
  have hPn:P t≠0:=by rw [hP0];exact actualUnitMomentumNonzero F _ _ hx hy hu
  have hS:|complexMomentumParameter (X t) (P t)|<1:=by rwa [hP0]
  have hH:=complexHamiltonian_curve_derivative hl F X P t xd (deriv P t) hX hPd.hasDerivAt hPn hS
  have hPos:∀ᶠ r in 𝓝 t,0<a r:=continuousAt_const.eventually_lt ha.continuousAt (by simp [a,hu])
  have hU:∀ᶠ r in 𝓝 t,Tangent (X r) (u r) ∧ F.F (X r) (u r)=1:=by
    filter_upwards [hnear,hPos] with r hr hPos'
    have htr:=tangentScaled (X r) (Y r) (a r)⁻¹ hr.2
    refine ⟨htr,?_⟩
    unfold u
    rw [F.posHomogeneous _ _ _ hr.1 hr.2 (inv_pos.mpr hPos'),inv_mul_cancel₀ hPos'.ne']
  have hHeq:(fun r=>complexHamiltonian hl F (X r) (P r))=ᶠ[𝓝 t] fun _=>1:=by
    filter_upwards [hnear,hU] with r hN hU'
    obtain ⟨hP,hSup,hPair⟩:=actualUnitMomentumLegendre F (X r) (u r) hN.1 hU'.1 hU'.2
    exact (actual_complex_hamiltonian_eq hl special hls F hF _ _ hN.1 hP
      (actualUnitMomentumNonzero F _ _ hN.1 hU'.1 hU'.2)).trans hSup
  have hzero:=hH.unique ((hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq hHeq)
  have hPair:(fun r=>dot (P r) (Y r))=ᶠ[𝓝 t] a:=by
    filter_upwards [hnear,hU,hPos] with r hN hU' ha'
    have h:= (actualUnitMomentumLegendre F (X r) (u r) hN.1 hU'.1 hU'.2).2.2
    change dot (P r) ((a r)⁻¹ • Y r)=1 at h
    rw [dotSmulRight] at h
    exact (inv_mul_eq_iff_eq_mul₀ ha'.ne').mp h |>.trans (mul_one _)
  have hd:=dotCurveDerivativeActual P Y t (deriv P t) yd hPd.hasDerivAt hY
  have hA:=ha.unique (hd.congr_of_eventuallyEq hPair.symm)
  have hV:=actual_complex_unit_velocity hl special hls F hF (X t) (Y t) hx hy hu hs
  let s:=complexMomentumParameter (X t) p
  let c:=complexProfileC hl F s
  let b:=deriv (actualComplexPhi hl F) s
  change Y t=(c/roundLength p) • p+b • cVertical (X t) at hV
  rw [hP0] at hzero hA
  change c*(dot p (deriv P t)/roundLength p)+b*(dot (deriv P t) (cVertical (X t))+dot p (cVertical xd))=0 at hzero
  change deriv a t=dot (deriv P t) (Y t)+dot p yd at hA
  have hPy:dot (deriv P t) (Y t)=(c/roundLength p)*dot p (deriv P t)+b*dot (deriv P t) (cVertical (X t)):=by
    rw [hV,dotAddRight,dotSmulRight,dotSmulRight,dotSwapActual (deriv P t) p]
  rw [hPy] at hA
  convert ha using 1
  rw [dotSubRight,dotSmulRight]
  change dot p yd - b * dot p (cVertical xd) = deriv a t
  simp only [div_eq_mul_inv] at hzero hA
  linarith only [hzero,hA]

end
end HomogeneousRanders
