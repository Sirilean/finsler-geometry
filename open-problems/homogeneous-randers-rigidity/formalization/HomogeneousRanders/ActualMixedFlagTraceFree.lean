import HomogeneousRanders.ActualMixedFlagDScalar

/-! The actual original trace-free mixed-flag identity, without
an equality-of-tested-curvatures hypothesis. The difference of
the tested curvature values is exactly the trace-free quadratic
value of the D correction, multiplied by the actual scalar
coefficient. This is equivalent to the paper's matrix identity
by polarization on the three-dimensional isotropy line. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped ContDiff

theorem actualFourJetsDifferenceQuotient (f g : ℝ→ℝ)
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (h0 : f 0=g 0) (h1 : deriv f 0=deriv g 0)
    (h2 : deriv (deriv f) 0=deriv (deriv g) 0)
    (h3 : deriv (deriv (deriv f)) 0=deriv (deriv (deriv g)) 0) :
    Tendsto (fun t=>(f t-g t)/t^4) (nhdsWithin 0 (Ioi 0))
      (nhds ((deriv (deriv (deriv (deriv f))) 0-deriv (deriv (deriv (deriv g))) 0)/24)) := by
  have hd : ∀ g : ℝ → ℝ, ContDiffAt ℝ ∞ g 0 → ContDiffAt ℝ ∞ (deriv g) 0 := fun g h => (h.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  have hf1 := hd _ hf
  have hg1 := hd _ hg
  have hf2 := hd _ hf1
  have hg2 := hd _ hg1
  have hf3 := hd _ hf2
  have hg3 := hd _ hg2
  have e1 := derivSubNearZero f g hf hg
  have e2 := (eventuallyEqDerivNear e1).trans (derivSubNearZero (deriv f) (deriv g) hf1 hg1)
  have e3 := (eventuallyEqDerivNear e2).trans (derivSubNearZero (deriv (deriv f)) (deriv (deriv g)) hf2 hg2)
  have e4 := (eventuallyEqDerivNear e3).trans (derivSubNearZero (deriv (deriv (deriv f))) (deriv (deriv (deriv g))) hf3 hg3)
  have hh := actualFourthJetQuotientLimit (fun t=>f t-g t) (hf.sub hg)
    (sub_eq_zero.mpr h0)
    (e1.eq_of_nhds.trans (sub_eq_zero.mpr h1))
    (e2.eq_of_nhds.trans (sub_eq_zero.mpr h2))
    (e3.eq_of_nhds.trans (sub_eq_zero.mpr h3))
  rw [e4.eq_of_nhds] at hh
  exact hh

theorem actualMixedFlagCurvatureDifference {k : ℕ} (hk : 2≤k)
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (x p e : Vec (QIndex k)) (V ξ η : Q4)
    (hm : QuaternionicMixedParameters x p e V) (κ κ₂ : ℝ)
    (hκ : MixedFlagValue F x p e ξ κ) (hκ₂ : MixedFlagValue F x p e η κ₂) :
    let v := momentCoordinates x p
    let c := phiC hk F v
    let D := mixedD hk F v
    κ-κ₂= -3*c^3*(1-Q4.sqNorm V)*
      (dot (matrixAct D (imagCoordinates ξ)) (imagCoordinates ξ)-
       dot (matrixAct D (imagCoordinates η)) (imagCoordinates η)) := by
  obtain ⟨hx,hp,hpp,hpV,hV,hVn,hxe,he,hdecomp⟩ := hm
  have hpN : p≠0 := by intro h;rw [h] at hpp;simp [dot] at hpp
  have hee : qHerm (fromReal e) (fromReal e)=Q4.one := qHermUnitFromSphere e he
  let v := momentCoordinates x p
  have hv : dot v v<1 := by unfold v momentCoordinates;rw [←hpV,imagCoordinatesNorm V hV];exact hVn
  have hm : QuaternionicMixedParameters x p e V := ⟨hx,hp,hpp,hpV,hV,hVn,hxe,he,hdecomp⟩
  obtain ⟨y,hyT,hy1,hmax⟩ := actualSupportMax F x p hx hp hpN
  have hyd := (actualAmbientSupportSmooth F x p hx hp hpN).differentiableAt (by simp)
  have hy : DualVelocity F x p y := ⟨hyT,hy1,fun u hu=>
    (supportDifferentialAtActualMax F x p y hx hp hpN hyT hy1.le hmax hyd u).trans (dotSwapActual u y)⟩
  let m := 4*k-1
  let ee : QIndex k≃Fin (m+1) := Fintype.equivFinOfCardEq (by simp [QIndex,m];omega)
  have hAtlas : HasAtlas (ι:=QIndex k) m := actualReindexAtlas ee.symm (actualRoundSphereAtlas m)
  obtain ⟨γ,hγ,hγ0,hγd⟩ := actualGlobalUnitGeodesic F hAtlas x y hx hyT hy1
  let b := fun t=>qHerm (fromReal e) (fromReal (γ t))
  let P := fun t=>roundUnitMomentum F (γ t) (deriv γ t)
  let vt := fun t=>momentCoordinates (γ t) (P t)
  let D := fun t=>mixedD hk F (vt t)
  let H := fun t=>support F.F (γ t) (P t)
  let c := phiC hk F (momentCoordinates x p)
  let μ := c*Real.sqrt (1-Q4.sqNorm V)
  have hμpos : 0<μ := mul_pos (actualMixedCPositive hk F hF _ hv) (Real.sqrt_pos.mpr (sub_pos.mpr hVn))
  have hvel := actualMixedHorizontalVelocity hk F hF x p e y V hx hp hpp hee hxe hy hv hdecomp
  have hb0 : b 0=Q4.zero := by unfold b;rw [hγ0,←qHermConj,hxe,Q4.conjZero]
  have hbD : HasQDerivAt b (Q4.realQ μ) 0 := by
    have hd := (hγ.1.differentiable (by simp) 0).hasDerivAt
    rw [hγd] at hd
    have hh := qHermCurveDerivativeActual (fun _=>e) γ 0 y 0 (hasDerivAt_const (0:ℝ) e) hd
    have hz : qHerm (fromReal (0:Vec (QIndex k))) (fromReal (γ 0))=Q4.zero := qHermZeroLeft _
    rw [hz,Q4.zeroAdd,hvel] at hh
    exact hh
  have hbs : ∀ i,ContDiffAt ℝ ∞ (fun t=>actualQCoordinates (b t) i) 0 := by
    intro i
    have hSmooth := hγ.1
    fin_cases i <;> simp [b,actualQCoordinates,qHerm,qSum,fromReal,Q4.mul,Q4.conj] <;> fun_prop
  have hstate := actualMixedStateSmallTime F m γ hγ x p y hx hp hpp hy hγ0 hγd hv
  have hv0 : vt 0=v := hstate.2.1
  have hDc : ContinuousAt D 0 := by
    have h := actualMixedDContinuous hk F hF v hv
    rw [←hv0] at h
    exact h.comp hstate.1.continuousAt
  have hD0 : D 0=mixedD hk F v := by unfold D;rw [hv0]
  let l := nhdsWithin (0:ℝ) (Ioi 0)
  have hl : NeBot l := by unfold l;rw [←mem_closure_iff_nhdsWithin_neBot,closure_Ioi];exact mem_Ici.mpr le_rfl
  letI := hl
  have hHc : ContinuousAt H 0 := by
    let R := fun t=>roundLength (primalMomentum F (γ t) (deriv γ t))
    have hRc : Continuous R := roundLengthContinuous.comp (actualPrimalMomentumAlongGeodesic F γ hγ).continuous
    have hR : ∀ t,0<R t := fun t=>roundLengthPositive _ (actualUnitMomentumNonzero F _ _
      (hγ.2.1 t).1 (hγ.2.1 t).2.1 (hγ.2.1 t).2.2)
    have heq : H=(fun t=>(R t)⁻¹) := by
      funext t
      have ht := hγ.2.1 t
      have hm := actualUnitMomentumLegendre F _ _ ht.1 ht.2.1 ht.2.2
      have hn := actualUnitMomentumNonzero F _ _ ht.1 ht.2.1 ht.2.2
      unfold H P roundUnitMomentum
      rw [supportHomogeneousPositive F _ _ _ (inv_pos.mpr (hR t)) ht.1 hm.1 hn,hm.2.1,mul_one]
    rw [heq]
    exact hRc.continuousAt.inv₀ (hR 0).ne'
  have hξ : Q4.Imaginary ξ := hκ.1
  have hη : Q4.Imaginary η := hκ₂.1
  have hξ1 : Q4.sqNorm ξ=1 := hκ.2.1
  have hη1 : Q4.sqNorm η=1 := hκ₂.2.1
  let J := fun t=>qIsotropyField (fromReal e) ξ (γ t)
  let K := fun t=>qIsotropyField (fromReal e) η (γ t)
  let M := fun t=>fibreHessian F.F (γ t) (deriv γ t) (J t) (J t)
  let N := fun t=>fibreHessian F.F (γ t) (deriv γ t) (K t) (K t)
  obtain ⟨hMs,hM0,hM1,hM2,hM3,hM4⟩ := actualMixedTestedFlagJet hk F hF hAtlas x p e y V ξ κ γ hγ hm hy hγ0 hγd hκ
  obtain ⟨hNs,hN0,hN1,hN2,hN3,hN4⟩ := actualMixedTestedFlagJet hk F hF hAtlas x p e y V η κ₂ γ hγ hm hy hγ0 hγd hκ₂
  let H₀ := support F.F x p
  let g := c*(1-Q4.sqNorm V)/H₀
  have hH₀ : 0<H₀ := supportPositiveAtTangent F x p hx hp hpN (supportSetsBounded F x p hx hp hpN p)
  have hH0 : H 0=H₀ := by
    unfold H H₀ P
    rw [hγ0,hγd,actualRoundMomentumOfDualVelocity F x p y hx hp hpp hy]
  have hdiff := actualFourJetsDifferenceQuotient M N hMs hNs
    (hM0.trans hN0.symm) (hM1.trans hN1.symm) (hM2.trans hN2.symm)
    (hM3.trans hN3.symm)
  rw [hM4,hN4] at hdiff
  have hlim0 := (hHc.tendsto.mono_left nhdsWithin_le_nhds).mul hdiff
  rw [hH0] at hlim0
  let Ua := fun t=>imagCoordinates (Q4.mul (Q4.mul (Q4.conj (b t)) ξ) (b t))
  let Ud := fun t=>imagCoordinates (Q4.mul (Q4.mul (Q4.conj (b t)) η) (b t))
  have hla := actualMixedCorrectionQuotient b μ ξ D hDc hb0 hbD hbs
  have hld := actualMixedCorrectionQuotient b μ η D hDc hb0 hbD hbs
  have hlim := hla.sub hld
  have hnormal : ∀ ξ,Q4.Imaginary ξ→∀ t,dot (P t) (qIsotropyField (fromReal e) ξ (γ t))=0 :=
    fun ξ hξ t=>actualIsotropyNormalMomentum F hF m hAtlas (fromReal e) hee γ hγ hb0 ξ hξ t
  have hEq : (fun t=>H t*((M t-N t)/t^4))=ᶠ[l]
      (fun t=>dot (matrixAct (D t) (Ua t)) (Ua t)/t^4-dot (matrixAct (D t) (Ud t)) (Ud t)/t^4) := by
    filter_upwards [nhdsWithin_le_nhds hstate.2.2] with t ht
    have htU := hγ.2.1 t
    obtain ⟨hPt,hPp,hPD⟩ := actualRoundUnitMomentumDualVelocity F _ _ htU.1 htU.2.1 htU.2.2
    have h1 := actualMixedKillingGram hk F hF (fromReal e) hee (γ t) (P t) (deriv γ t)
      htU.1 hPt hPp hPD ξ ξ (qIsotropyFieldTangent _ _ hξ _) (qIsotropyFieldTangent _ _ hξ _)
      (hnormal ξ hξ t) (hnormal ξ hξ t) ht
    have h2 := actualMixedKillingGram hk F hF (fromReal e) hee (γ t) (P t) (deriv γ t)
      htU.1 hPt hPp hPD η η (qIsotropyFieldTangent _ _ hη _) (qIsotropyFieldTangent _ _ hη _)
      (hnormal η hη t) (hnormal η hη t) ht
    change H t*M t= _+dot (matrixAct (D t) (Ua t)) (Ua t) at h1
    change H t*N t= _+dot (matrixAct (D t) (Ud t)) (Ud t) at h2
    rw [←Q4.sqNorm,hξ1,mul_one] at h1
    rw [←Q4.sqNorm,hη1,mul_one] at h2
    calc
      _=(H t*M t-H t*N t)/t^4 := by ring
      _=(dot (matrixAct (D t) (Ua t)) (Ua t)-dot (matrixAct (D t) (Ud t)) (Ud t))/t^4 := by
        congr 1
        linarith [h1,h2]
      _=_ := sub_div _ _ _

  have hh := tendsto_nhds_unique (hlim0.congr' hEq) hlim
  have hc : 0<c := actualMixedCPositive hk F hF _ hv
  have hqpos : 0<1-Q4.sqNorm V := sub_pos.mpr hVn
  have hg : H₀*g=c*(1-Q4.sqNorm V) := by unfold g;field_simp [hH₀.ne']
  have hμ4 : μ^4=c^4*(1-Q4.sqNorm V)^2 := by
    unfold μ
    rw [mul_pow,show (Real.sqrt (1-Q4.sqNorm V))^4=((Real.sqrt (1-Q4.sqNorm V))^2)^2 by ring,
      Real.sq_sqrt hqpos.le]
  rw [hμ4] at hh
  let A := dot (matrixAct (D 0) (imagCoordinates ξ)) (imagCoordinates ξ)
  let B := dot (matrixAct (D 0) (imagCoordinates η)) (imagCoordinates η)
  change H₀*((-8*κ*g-(-8*κ₂*g))/24)=c^4*(1-Q4.sqNorm V)^2*A-c^4*(1-Q4.sqNorm V)^2*B at hh
  have he : c*(1-Q4.sqNorm V)*(κ-κ₂+3*c^3*(1-Q4.sqNorm V)*(A-B))=0 := by
    linear_combination -3*hh-(κ-κ₂)*hg
  have hzero := (mul_eq_zero.mp he).resolve_left (mul_ne_zero hc.ne' hqpos.ne')
  have hres : κ-κ₂= -3*c^3*(1-Q4.sqNorm V)*(A-B) := by linarith
  unfold A B at hres
  rwa [hD0] at hres

/-- Each actual mixed unit isotropy direction has a tested curvature
value: choose the genuine dual velocity and lift its two tangent
vectors to an actual atlas chart, then use the positive normal
Hessian denominator. This rules out vacuous use of the test. -/
theorem actualMixedFlagValueExists {k : ℕ} (hk : 2≤k)
    (F : SphereMetric (QIndex k)) (x p e : Vec (QIndex k))
    (V ξ : Q4) (hm : QuaternionicMixedParameters x p e V)
    (hξ : Q4.Imaginary ξ) (hξ1 : Q4.sqNorm ξ=1) :
    ∃ K, MixedFlagValue F x p e ξ K := by
  obtain ⟨hx,hp,hpp,hpV,hV,hVn,hxe,he,hdecomp⟩ := hm
  have hpN : p≠0 := by intro h;rw [h] at hpp;simp [dot] at hpp
  obtain ⟨y,hyT,hy1,hmax⟩ := actualSupportMax F x p hx hp hpN
  have hyd := (actualAmbientSupportSmooth F x p hx hp hpN).differentiableAt (by simp)
  have hy : DualVelocity F x p y := ⟨hyT,hy1,fun u hu=>
    (supportDifferentialAtActualMax F x p y hx hp hpN hyT hy1.le hmax hyd u).trans (dotSwapActual u y)⟩
  have hyn : y≠0 := by intro h;rw [h,F.zero x hx] at hy1;norm_num at hy1
  let Z := rightAct e ξ
  have hZ : Tangent x Z := by
    change dot x (rightAct e ξ)=0
    rw [←qHermRealPart,qHermRightActionActual,hxe]
    simp [Q4.mul,Q4.zero]
  have hee : qHerm (fromReal e) (fromReal e)=Q4.one := qHermUnitFromSphere e he
  have hmp := actualMixedHorizontalMomentum x p e V hee hxe hdecomp
  have hpZ : dot p Z=0 := by
    unfold Z
    rw [←qMomentPairingActual,hmp]
    simp [Q4.realQ,Q4.scale,Q4.one,Q4.ip,show ξ.r=0 from hξ]
  have hZn : Z≠0 := by
    intro h
    have hh := realRightActionNorm e ξ
    change dot Z Z=dot e e*Q4.sqNorm ξ at hh
    rw [h,he,hξ1] at hh
    norm_num [dot] at hh
  have hpn := actualRoundMomentumOfDualVelocity F x p y hx hp hpp hy
  have hP := actualUnitMomentumNonzero F x y hx hyT hy1
  have hR : 0<roundLength (primalMomentum F x y) := roundLengthPositive _ hP
  have hM : dot (primalMomentum F x y) Z=0 := by
    rw [←hpn,roundUnitMomentum,dotSmulLeft] at hpZ
    exact (mul_eq_zero.mp hpZ).resolve_left (inv_ne_zero hR.ne')
  have hHZ : fibreHessian F.F x y y Z=0 := by
    rw [energyHessianEulerActual F x y Z hx hyT hZ hyn,←primalMomentumPairing F x y Z hx hZ,hM]
  let m := 4*k-1
  let ee : QIndex k≃Fin (m+1) := Fintype.equivFinOfCardEq (by simp [QIndex,m];omega)
  have hAtlas : HasAtlas (ι:=QIndex k) m := actualReindexAtlas ee.symm (actualRoundSphereAtlas m)
  obtain ⟨C,q,hq,hC⟩ := hAtlas x hx
  obtain ⟨v,hv,_⟩ := C.tangentBijective q hq y (by rwa [hC])
  obtain ⟨u,hu,_⟩ := C.tangentBijective q hq Z (by rwa [hC])
  have hvN : v≠0 := by intro h;rw [h,map_zero] at hv;exact hyn hv.symm
  have huN : u≠0 := by intro h;rw [h,map_zero] at hu;exact hZn hu.symm
  let G := gMatrix (chartEnergy F C) q v
  let R := curvatureMatrix (chartEnergy F C) q v
  have hnormal : bilinear G v u=0 := by
    have h := actualChartBilinearHessian F C q v u v hq hvN
    rw [hC,hv,hu,actualPrimalHessianSymm F x y Z y hx hyT hyn,hHZ] at h
    exact h
  let K := bilinear G (matrixAct R u) u/bilinear G u u
  have hpos : 0<bilinear G u u := actualChartMatrixPositive F C q v u hq hvN huN
  refine ⟨K,hξ,hξ1,y,hy,C,q,v,u,hq,hC,hv,hu,hnormal,?_⟩
  unfold K
  exact (div_mul_cancel₀ (bilinear G (matrixAct R u) u) hpos.ne').symm

end
end HomogeneousRanders
