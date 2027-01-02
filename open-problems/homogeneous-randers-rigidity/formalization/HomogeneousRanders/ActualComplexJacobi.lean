import HomogeneousRanders.ActualComplexFlow
import HomogeneousRanders.ActualAngularJacobiNormalField
import HomogeneousRanders.ActualNormalizedScalarHigherRank

namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ContDiff

theorem complexFlowRotation_preserves_dot {l:ℕ} (θ:ℝ) (x y:Vec (CIndex l)):
    dot (complexFlowRotation θ x) (complexFlowRotation θ y)=dot x y:=by
  unfold complexFlowRotation
  rw [dotAddLeft,dotAddRight,dotAddRight,dotSmulLeft,dotSmulLeft,dotSmulLeft,dotSmulLeft,
    dotSmulRight,dotSmulRight,dotSmulRight,dotSmulRight,cVertical_skew,cVertical_preserves_dot]
  linear_combination (dot x y) * Real.sin_sq_add_cos_sq θ

theorem complex_horizontal_orbit {l:ℕ} (hl:2≤l) (r:ℝ):
    let x:=complexBaseX hl
    let e:=complexFlowRotation r (complexBaseE hl)
    Tangent x e ∧ dot e e=1 ∧ dot e (cVertical x)=0:=by
  obtain ⟨hx,hE,hxe,hJe⟩:=complex_base_pair hl
  let x:=complexBaseX hl
  let e:=complexBaseE hl
  have hJ:Tangent x (cVertical e):=by
    change dot x (cVertical e)=0
    rw [dotSwapActual x (cVertical e),cVertical_skew,dotSwapActual e (cVertical x),hJe,neg_zero]
  refine ⟨?_,?_,?_⟩
  · change dot x (complexFlowRotation r e)=0
    unfold complexFlowRotation;rw [dotAddRight,dotSmulRight,dotSmulRight,hxe,hJ];ring
  · rw [complexFlowRotation_preserves_dot];exact hE
  · unfold complexFlowRotation;rw [dotAddLeft,dotSmulLeft,dotSmulLeft,cVertical_preserves_dot,dotSwapActual e x,dotSwapActual e (cVertical x),hxe,hJe];ring

def complexAngularMomentum {l:ℕ} (hl:2≤l) (s r:ℝ):Vec (CIndex l):=
  s • cVertical (complexBaseX hl)+Real.sqrt (1-s^2) • complexFlowRotation r (complexBaseE hl)

theorem complexAngularMomentum_data {l:ℕ} (hl:2≤l) (s r:ℝ) (hs:|s|<1):
    let n:=complexAngularMomentum hl s r
    Tangent (complexBaseX hl) n ∧ dot n n=1 ∧ dot n (cVertical (complexBaseX hl))=s:=by
  obtain ⟨hx,_,_,_⟩:=complex_base_pair hl
  obtain ⟨he,he1,hJe⟩:=complex_horizontal_orbit hl r
  have hJ:=cVertical_preserves_dot (complexBaseX hl) (complexBaseX hl)
  have hSq:=Real.sq_sqrt (show 0≤1-s^2 by nlinarith [abs_lt.mp hs])
  unfold complexAngularMomentum
  refine ⟨?_,?_,?_⟩
  · unfold Tangent;rw [dotAddRight,dotSmulRight,dotSmulRight,cVertical_orthogonal,he];ring
  · rw [dotAddLeft,dotAddRight,dotAddRight,dotSmulLeft,dotSmulLeft,dotSmulLeft,dotSmulLeft,
      dotSmulRight,dotSmulRight,dotSmulRight,dotSmulRight,hJ,hx,he1,dotSwapActual (cVertical (complexBaseX hl)) (complexFlowRotation r (complexBaseE hl)),hJe]
    nlinarith
  · rw [dotAddLeft,dotSmulLeft,dotSmulLeft,hJ,hx,hJe];ring

theorem actual_complex_dual_velocity_formula {l:ℕ} (hl:2≤l) (special:Bool) (hls:special=true→3≤l)
    (F:SphereMetric (CIndex l)) (hF:ComplexStandardInvariant special F)
    (x n:Vec (CIndex l)) (hx:OnSphere x) (hn:Tangent x n) (hnU:dot n n=1)
    (hs:|dot n (cVertical x)|<1):
    let s:=dot n (cVertical x)
    let y:=complexProfileC hl F s • n+deriv (actualComplexPhi hl F) s • cVertical x
    DualVelocity F x n y:=by
  let s:=dot n (cVertical x)
  let c:=complexProfileC hl F s
  let b:=deriv (actualComplexPhi hl F) s
  let y:=c • n+b • cVertical x
  have hn0:n≠0:=by intro H;rw [H] at hnU;simp [dot] at hnU
  obtain ⟨v,hvT,hv1,hmax⟩:=actualSupportMax F x n hx hn hn0
  have hds:=(actualAmbientSupportSmooth F x n hx hn hn0).differentiableAt (by simp)
  have hdual:DualVelocity F x n v:=⟨hvT,hv1,fun u hu=>(supportDifferentialAtActualMax F x n v hx hn hn0 hvT hv1.le hmax hds u).trans (dotSwapActual u v)⟩
  have hR:roundLength n=1:=by rw [roundLength,hnU,Real.sqrt_one]
  have hS:complexMomentumParameter x n=s:=by unfold complexMomentumParameter;rw [hR,div_one]
  have hvN:=actualRoundMomentumOfDualVelocity F x n v hx hn hnU hdual
  let p:=primalMomentum F x v
  have hp0:p≠0:=actualUnitMomentumNonzero F x v hx hvT hv1
  have hP:roundLength p • n=p:=by
    change (roundLength p)⁻¹ • p=n at hvN
    rw [←hvN,smul_smul,mul_inv_cancel₀ (roundLengthPositive _ hp0).ne',one_smul]
  have hsp:complexMomentumParameter x p=s:=by
    change dot p (cVertical x)/roundLength p=s
    rw [div_eq_inv_mul,←dotSmulLeft]
    rw [show (roundLength p)⁻¹ • p=n from hvN]
  have hV:=actual_complex_unit_velocity hl special hls F hF x v hx hvT hv1 (by rw [hsp];exact hs)
  change v=(complexProfileC hl F (complexMomentumParameter x p)/roundLength p) • p+
    deriv (actualComplexPhi hl F) (complexMomentumParameter x p) • cVertical x at hV
  rw [hsp,div_eq_mul_inv,←smul_smul,show (roundLength p)⁻¹ • p=n from hvN] at hV
  change DualVelocity F x n (complexProfileC hl F s • n+deriv (actualComplexPhi hl F) s • cVertical x)
  rw [←hV];exact hdual

theorem actual_complex_jacobi_first_zero {l d:ℕ} (hl:2≤l) (special:Bool) (hls:special=true→3≤l)
    (F:SphereMetric (CIndex l)) (hF:ComplexStandardInvariant special F)
    (hflag:ScalarFlag d F) (s:ℝ) (hs:|s|<1):
    let c:=complexProfileC hl F s
    ∃ γ J,UnitGeodesic d F γ ∧ NormalJacobi d F γ J ∧ J 0=0 ∧ deriv J 0≠0 ∧
      0<c ∧ J (Real.pi/c)=0 ∧ ∀ t,0<t→t<Real.pi/c→J t≠0:=by
  let x:=complexBaseX hl
  let e:=complexBaseE hl
  let A:=Real.sqrt (1-s^2)
  let c:=complexProfileC hl F s
  let b:=deriv (actualComplexPhi hl F) s
  let n:=complexAngularMomentum hl s
  let y:=fun r=>c • n r+b • cVertical x
  let w:= (c*A) • cVertical e
  have hc:0<c:=actual_complex_c_positive hl special hls F hF s hs
  have hA:0<A:=Real.sqrt_pos.2 (by nlinarith [abs_lt.mp hs])
  obtain ⟨hx,hE,hxe,hJe⟩:=complex_base_pair hl
  have hdata (r:ℝ):Tangent x (n r) ∧ dot (n r) (n r)=1 ∧ dot (n r) (cVertical x)=s:=
    complexAngularMomentum_data hl s r hs
  have hy (r:ℝ):DualVelocity F x (n r) (y r):=by
    have h:=actual_complex_dual_velocity_formula hl special hls F hF x (n r) hx (hdata r).1 (hdata r).2.1 (by rw [(hdata r).2.2];exact hs)
    simpa [y,c,b,(hdata r).2.2] using h
  have hyD:HasDerivAt y w 0:=by
    have hR:=complexFlowRotation_derivative 1 (fun _=>e) 0 0 (hasDerivAt_const 0 e)
    have hnD:HasDerivAt n (A • cVertical e) 0:=by
      simpa [n,complexAngularMomentum,complexFlowRotation_zero] using
        ((hasDerivAt_const 0 (s • cVertical x)).add (hR.const_smul A))
    have hd := (hnD.const_smul c).add (hasDerivAt_const 0 (b • cVertical x))
    rw [add_zero,smul_smul] at hd
    exact hd
  have hw:Tangent x w:=by
    unfold Tangent w;rw [dotSmulRight,dotSwapActual x (cVertical e),cVertical_skew,dotSwapActual e (cVertical x),hJe];ring
  have horth:fibreHessian F.F x (y 0) (y 0) w=0:=by
    have hyn:y 0≠0:=by intro H;have h:=(hy 0).2.1;rw [H,F.zero x hx] at h;norm_num at h
    rw [energyHessianEulerActual F x (y 0) w hx (hy 0).1 hw hyn]
    have hE := (fibreEnergyContDiffAt F x (y 0) hx (hy 0).1 hyn).differentiableAt (by simp)
    have hEnergy : (energy F.F x ∘ y) = fun _ => (1:ℝ)^2/2 := by
      funext r; simp only [Function.comp_apply,energy,(hy r).2.1]
    have hd := hE.hasFDerivAt.comp_hasDerivAt 0 hyD
    rw [hEnergy] at hd
    exact hd.unique (hasDerivAt_const 0 _)
  let P:=actualUnitFlowFamily F hflag.1
  let γ:=fun t=>(P.flow (x,y 0) t).1
  let J:=fun t=>(actualFamilyVariation P (x,y 0) ((0:Vec (CIndex l)),w) t).1
  have hz:(x,y 0)∈finslerUnitTangentLocus F:=⟨hx,(hy 0).1,(hy 0).2.1⟩
  have hγ:UnitGeodesic d F γ:=(P.geodesic _ hz).1
  obtain ⟨hJ,hJ0,hJd,_⟩:=actualNormalAngularJacobi P x (y 0) w hx (hy 0).1 hw (hy 0).2.1 horth
  have hw0:w≠0:=by
    intro he
    have H:=congrArg (fun z=>dot z z) he
    dsimp only at H
    rw [show w=(c*A) • cVertical e from rfl,dotSmulLeft,dotSmulRight,cVertical_preserves_dot,hE] at H
    simp [dot] at H;exact H.elim hc.ne' hA.ne'
  have hFormula (r t:ℝ):
      (P.flow (x,y r) t).1=complexFlowRotation (b*t) (Real.cos (c*t) • x+Real.sin (c*t) • n r):=by
    let δ:=fun t=>(P.flow (x,y r) t).1
    have hz':(x,y r)∈finslerUnitTangentLocus F:=⟨hx,(hy r).1,(hy r).2.1⟩
    have hδ:UnitGeodesic d F δ:=(P.geodesic _ hz').1
    have hδ0:δ 0=x:=by unfold δ;rw [P.initial]
    have hδd:deriv δ 0=y r:=by rw [(P.geodesic _ hz').2 0,P.initial]
    have hN:=actualRoundMomentumOfDualVelocity F x (n r) (y r) hx (hdata r).1 (hdata r).2.1 (hy r)
    have hsD:|complexMomentumParameter (δ 0) (primalMomentum F (δ 0) (deriv δ 0))|<1:=by
      rw [hδ0,hδd]
      have H:complexMomentumParameter x (primalMomentum F x (y r))=dot (n r) (cVertical x):=by
        unfold complexMomentumParameter
        rw [div_eq_inv_mul,←dotSmulLeft]
        change dot (roundUnitMomentum F x (y r)) (cVertical x)=_
        rw [hN]
      rwa [H,(hdata r).2.2]
    have H:=actual_complex_geodesic_formula hl special hls F hF hflag.1 δ hδ hsD t
    rw [hδ0,hδd,hN] at H
    have hSv:complexMomentumParameter x (primalMomentum F x (y r))=s:=by
      unfold complexMomentumParameter;rw [div_eq_inv_mul,←dotSmulLeft]
      change dot (roundUnitMomentum F x (y r)) (cVertical x)=s
      rw [hN,(hdata r).2.2]
    rwa [hSv] at H
  have hJformula (t:ℝ):J t=complexFlowRotation (b*t) ((A*Real.sin (c*t)) • cVertical e):=by
    have hCurve:HasDerivAt (fun r:ℝ=>(x,y r)) ((0:Vec (CIndex l)),w) 0:=(hasDerivAt_const 0 x).prodMk hyD
    have hD:=actualFamilyVariationFromCurve P (x,y 0) ((0:Vec (CIndex l)),w) (fun r=>(x,y r)) rfl hCurve t
    have hD1:HasDerivAt (fun r:ℝ=>(P.flow (x,y r) t).1) (J t) 0:=
      (ContinuousLinearMap.fst ℝ (Vec (CIndex l)) (Vec (CIndex l))).hasFDerivAt.comp_hasDerivAt 0 hD
    have hR:=complexFlowRotation_derivative 1 (fun _=>e) 0 0 (hasDerivAt_const 0 e)
    have hnD:HasDerivAt n (A • cVertical e) 0:=by
      simpa [n,complexAngularMomentum,complexFlowRotation_zero] using ((hasDerivAt_const 0 (s • cVertical x)).add (hR.const_smul A))
    have hD2:=((hasDerivAt_const 0 (Real.cos (c*t) • x)).add (hnD.const_smul (Real.sin (c*t))))
    let L:Vec (CIndex l)→L[ℝ]Vec (CIndex l):=
      Real.cos (b*t) • ContinuousLinearMap.id ℝ _+Real.sin (b*t) • cVerticalLinear.toContinuousLinearMap
    have hD3:=L.hasFDerivAt.comp_hasDerivAt 0 hD2
    have hEq:(fun r:ℝ=>(P.flow (x,y r) t).1)=(fun r=>L (Real.cos (c*t) • x+Real.sin (c*t) • n r)):=funext fun r=>hFormula r t
    rw [hEq] at hD1
    have H:=hD1.unique hD3
    change J t = L ((A * Real.sin (c*t)) • cVertical e)
    simpa only [zero_add,smul_smul,mul_comm] using H
  refine ⟨γ,J,hγ,hJ,hJ0,by rwa [hJd],hc,?_,?_⟩
  · rw [hJformula,show c*(Real.pi/c)=Real.pi by field_simp [hc.ne'],Real.sin_pi,mul_zero,zero_smul]
    have hzv : cVertical (0:Vec (CIndex l)) = 0 := map_zero cVerticalLinear
    simp [complexFlowRotation,hzv]
  · intro t ht htπ H
    have hnorm:=complexFlowRotation_preserves_dot (b*t) ((A*Real.sin (c*t)) • cVertical e) ((A*Real.sin (c*t)) • cVertical e)
    rw [←hJformula,H,dotSmulLeft,dotSmulRight,cVertical_preserves_dot,hE] at hnorm
    have hSin:=Real.sin_pos_of_pos_of_lt_pi (mul_pos hc ht) (by simpa [mul_comm] using (lt_div_iff₀ hc).mp htπ)
    simp [dot] at hnorm
    exact hnorm.elim hA.ne' hSin.ne'

end
end HomogeneousRanders
