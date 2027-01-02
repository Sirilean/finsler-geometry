import HomogeneousRanders.ActualComplexProfile
import HomogeneousRanders.ActualMixedHamiltonMomentum
import HomogeneousRanders.SupportHessianPositive

namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators ContDiff
open Filter Topology

def complexMomentumParameter {l:ℕ} (x p:Vec (CIndex l)):ℝ:=dot p (cVertical x)/roundLength p

def complexProfileC {l:ℕ} (hl:2≤l) (F:SphereMetric (CIndex l)) (s:ℝ):ℝ:=
  actualComplexPhi hl F s-s*deriv (actualComplexPhi hl F) s

def complexHamiltonian {l:ℕ} (hl:2≤l) (F:SphereMetric (CIndex l)) (x p:Vec (CIndex l)):ℝ:=
  roundLength p*actualComplexPhi hl F (complexMomentumParameter x p)

theorem actual_complex_hamiltonian_eq {l:ℕ} (hl:2≤l) (special:Bool) (hls:special=true→3≤l)
    (F:SphereMetric (CIndex l)) (hF:ComplexStandardInvariant special F)
    (x p:Vec (CIndex l)) (hx:OnSphere x) (hp:Tangent x p) (hpn:p≠0):
    complexHamiltonian hl F x p=support F.F x p:=by
  rw [actual_complex_support_profile hl special hls F hF x p hx hp hpn]
  unfold complexHamiltonian complexMomentumParameter
  rw [dotSmulLeft,div_eq_mul_inv,mul_comm (roundLength p)⁻¹]
  
theorem complex_momentum_parameter_bound {l:ℕ} (x p:Vec (CIndex l)) (hx:OnSphere x) (hp:p≠0):
    |complexMomentumParameter x p|≤1:=by
  let n:=(roundLength p)⁻¹ • p
  have H:=complex_vertical_parameter_bound x n hx (normalizedRoundDirection p hp)
  simpa [complexMomentumParameter,n,dotSmulLeft,div_eq_mul_inv,mul_comm] using H

theorem complexHamiltonian_curve_derivative {l:ℕ} (hl:2≤l) (F:SphereMetric (CIndex l))
    (X P:ℝ→Vec (CIndex l)) (t:ℝ) (xd pd:Vec (CIndex l))
    (hX:HasDerivAt X xd t) (hP:HasDerivAt P pd t) (hp:P t≠0)
    (hs:|complexMomentumParameter (X t) (P t)|<1):
    let x:=X t
    let p:=P t
    let R:=roundLength p
    let s:=complexMomentumParameter x p
    let c:=complexProfileC hl F s
    let b:=deriv (actualComplexPhi hl F) s
    HasDerivAt (fun u=>complexHamiltonian hl F (X u) (P u))
      (c*(dot p pd/R)+b*(dot pd (cVertical x)+dot p (cVertical xd))) t:=by
  let x:=X t
  let p:=P t
  let R:=roundLength p
  let V:=dot p (cVertical x)
  let s:=complexMomentumParameter x p
  let D:=dot p pd/R
  let W:=dot pd (cVertical x)+dot p (cVertical xd)
  have hR:0<R:=roundLengthPositive p hp
  have hRd:HasDerivAt (fun u=>roundLength (P u)) D t:=by
    have hd:=dotCurveDerivativeActual P P t pd pd hP hP
    have he:=hd.sqrt (roundDotSelfPositive p hp).ne'
    convert he using 1
    rw [dotSwapActual pd p]
    unfold D R roundLength
    ring
  have hJ:=cVerticalLinear.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hX
  have hV:HasDerivAt (fun u=>dot (P u) (cVertical (X u))) W t:=
    dotCurveDerivativeActual P (fun u=>cVertical (X u)) t pd (cVertical xd) hP hJ
  have hsD:HasDerivAt (fun u=>complexMomentumParameter (X u) (P u)) ((W*R-V*D)/R^2) t:=
    hV.div hRd hR.ne'
  have hφ:HasDerivAt (actualComplexPhi hl F) (deriv (actualComplexPhi hl F) s) s:=
    ((actual_complex_profile_smooth hl F s hs).differentiableAt (by simp)).hasDerivAt
  have hH:=hRd.mul (hφ.comp t hsD)
  convert hH using 1
  unfold complexProfileC s complexMomentumParameter
  change (actualComplexPhi hl F (V/R)-(V/R)*deriv (actualComplexPhi hl F) (V/R))*D+
    deriv (actualComplexPhi hl F) (V/R)*W=
    D*actualComplexPhi hl F (V/R)+R*(deriv (actualComplexPhi hl F) (V/R)*((W*R-V*D)/R^2))
  field_simp [hR.ne'];ring

theorem actual_complex_unit_velocity {l:ℕ} (hl:2≤l) (special:Bool) (hls:special=true→3≤l)
    (F:SphereMetric (CIndex l)) (hF:ComplexStandardInvariant special F)
    (x y:Vec (CIndex l)) (hx:OnSphere x) (hy:Tangent x y) (hu:F.F x y=1)
    (hs:|complexMomentumParameter x (primalMomentum F x y)|<1):
    let p:=primalMomentum F x y
    let R:=roundLength p
    let s:=complexMomentumParameter x p
    y=(complexProfileC hl F s/R) • p+deriv (actualComplexPhi hl F) s • cVertical x:=by
  let p:=primalMomentum F x y
  let R:=roundLength p
  let s:=complexMomentumParameter x p
  let c:=complexProfileC hl F s
  let b:=deriv (actualComplexPhi hl F) s
  let Y:=(c/R) • p+b • cVertical x
  obtain ⟨hp,hH,hpy⟩:=actualUnitMomentumLegendre F x y hx hy hu
  have hpn:=actualUnitMomentumNonzero F x y hx hy hu
  have hR:=roundLengthPositive p hpn
  have hY:Tangent x Y:=by
    unfold Tangent Y
    rw [dotAddRight,dotSmulRight,dotSmulRight,hp,cVertical_orthogonal];ring
  have hpair (w:Vec (CIndex l)) (hw:Tangent x w):dot w y=dot w Y:=by
    have hd:=complexHamiltonian_curve_derivative hl F (fun _=>x) (fun t:ℝ=>p+t • w) 0 0 w
      (hasDerivAt_const 0 x) (affineHasDerivAt p w 0) (by simpa using hpn) (by simpa using hs)
    have hds:=(actualAmbientSupportSmooth F x p hx hp hpn).differentiableAt (by simp)
    have hdot:=supportDifferentialAtActualMax F x p y hx hp hpn hy hu.le (hpy.trans hH.symm) hds w
    have hline:=hds.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) (affineHasDerivAt p w 0) (by simp)
    rw [hdot] at hline
    have he:∀ᶠ t:ℝ in 𝓝 0,p+t • w≠0:=
      (show Continuous (fun t:ℝ=>p+t • w) by fun_prop).continuousAt.eventually_ne (by simpa using hpn)
    have hev:(fun t:ℝ=>complexHamiltonian hl F x (p+t • w))=ᶠ[𝓝 0] fun t=>support F.F x (p+t • w):=
      he.mono fun t ht=>actual_complex_hamiltonian_eq hl special hls F hF x (p+t • w) hx (tangentAffine x p w hp hw t) ht
    have H:=hline.unique (hd.congr_of_eventuallyEq hev.symm)
    change dot w y=dot w Y
    unfold Y
    rw [dotAddRight,dotSmulRight,dotSmulRight,dotSwapActual w p]
    have hzero : cVertical (0:Vec (CIndex l))=0 := map_zero cVerticalLinear  
    simp [zero_smul,hzero,dot] at H
    simp only [R,s,c,b,dot]
    rw [H]
    ring
  have hd:Tangent x (y-Y):=by unfold Tangent;rw [dotSubRight,hy,hY,sub_zero]
  have H:=hpair (y-Y) hd
  have he:dot (y-Y) (y-Y)=0:=by rw [dotSubRight,H,sub_self]
  exact sub_eq_zero.mp (roundDotSelfZero _ he)

end
end HomogeneousRanders
