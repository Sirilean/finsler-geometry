import HomogeneousRanders.ActualComplexNormVariation
import HomogeneousRanders.CanonicalEulerLagrange
import HomogeneousRanders.ActualGlobalKillingMomentum

namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators
open Filter Topology Set
variable {l d:ℕ}

theorem actualComplexChartBaseDerivative
    (hl:2≤l) (special:Bool) (hls:special=true→3≤l)
    (F : SphereMetric (CIndex l)) (hF:ComplexStandardInvariant special F)
    (C : SphereChart (CIndex l) d) (q v : Vec (Fin d))
    (hq : q∈C.U) (hu : F.F (C.X q) (fderiv ℝ C.X q v)=1)
    (hs:|complexMomentumParameter (C.X q) (primalMomentum F (C.X q) (fderiv ℝ C.X q v))|<1)
    (i : Fin d) :
    dX (chartEnergy F C) q v i=
      dot (primalMomentum F (C.X q) (fderiv ℝ C.X q v))
        (((fderiv ℝ (fderiv ℝ C.X) q) (localBasis i)) v-
          deriv (actualComplexPhi hl F) (complexMomentumParameter (C.X q) (primalMomentum F (C.X q) (fderiv ℝ C.X q v))) • cVertical (fderiv ℝ C.X q (localBasis i))) := by
  let a := fun s : ℝ=>q+s • localBasis i
  let X := fun s=>C.X (a s)
  let Y := fun s=>fderiv ℝ C.X (a s) v
  have ha := affineHasDerivAt q (localBasis i) 0
  have ha0 : a 0=q := by simp [a]
  have hC := C.smoothX.contDiffAt (C.openU.mem_nhds hq)
  have hXd : HasDerivAt X (fderiv ℝ C.X q (localBasis i)) 0 := by
    have h := ((hC.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt_of_eq (0:ℝ) ha ha0.symm
    simpa [a] using h
  have hYd : HasDerivAt Y (((fderiv ℝ (fderiv ℝ C.X) q) (localBasis i)) v) 0 := by
    have h := ((hC.fderiv_right (m := (⊤ : ℕ∞)) (by simp) |>.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt_of_eq (0:ℝ) ha ha0.symm
    simpa [a] using h.clm_apply (hasDerivAt_const 0 v)
  have hnearQ : ∀ᶠ s in nhds (0:ℝ),a s∈C.U :=
    ha.continuousAt.eventually (C.openU.mem_nhds (by simpa [a] using hq))
  have hnear : ∀ᶠ s in nhds (0:ℝ),OnSphere (X s) ∧ Tangent (X s) (Y s) := by
    filter_upwards [hnearQ] with s hs
    exact ⟨C.sphereImage _ hs,C.tangentImage _ hs _⟩
  have hN := actual_complex_norm_curve_derivative hl special hls F hF X Y 0 _ _ hXd hYd
    (by simpa [X,ha0] using C.sphereImage q hq)
    (by simpa [X,Y,ha0] using C.tangentImage q hq v)
    (by simpa [X,Y,ha0] using hu) (by simpa [X,Y,ha0] using hs) hnear
  have hE := (hN.pow 2).div_const 2
  have hv : v≠0 := by
    intro h;rw [h,map_zero,F.zero _ (C.sphereImage q hq)] at hu;norm_num at hu
  have hL := (actualChartEnergyJointSmooth F C q v hq hv).differentiableAt (by simp)
  have hBase : DifferentiableAt ℝ (fun p=>chartEnergy F C p v) q :=
    hL.comp (g := Function.uncurry (chartEnergy F C)) q (by fun_prop : DifferentiableAt ℝ (fun p : Vec (Fin d)=>(p,v)) q)
  have hD := hBase.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) ha ha0.symm
  have hEq := hD.unique hE
  simpa [a,X,Y,chartEnergy,energy,dX,hu] using hEq

theorem actualComplexAmbientMomentumEquation
    (hl:2≤l) (special:Bool) (hls:special=true→3≤l)
    (F : SphereMetric (CIndex l)) (hF:ComplexStandardInvariant special F)
    (hAtlas : HasAtlas (ι:=CIndex l) d)
    (γ : ℝ→Vec (CIndex l)) (hγ : UnitGeodesic d F γ) (t : ℝ)
    (hs:|complexMomentumParameter (γ t) (primalMomentum F (γ t) (deriv γ t))|<1) :
    let P := fun s=>primalMomentum F (γ s) (deriv γ s)
    let s:=complexMomentumParameter (γ t) (P t)
    deriv P t=(-(complexProfileC hl F s)*roundLength (P t)) • γ t+deriv (actualComplexPhi hl F) s • cVertical (P t) := by
  let P := fun s=>primalMomentum F (γ s) (deriv γ s)
  let x := γ t
  let y := deriv γ t
  let p := P t
  let r := roundLength p
  let s:=complexMomentumParameter x p
  let c:=complexProfileC hl F s
  let b:=deriv (actualComplexPhi hl F) s
  let Z := deriv P t-((-c*r) • x+b • cVertical p)
  obtain ⟨hx,hy,hu⟩ := hγ.2.1 t
  obtain ⟨hp,hH,hpy⟩ := actualUnitMomentumLegendre F x y hx hy hu
  have hpn:=actualUnitMomentumNonzero F x y hx hy hu
  have hR:=roundLengthPositive p hpn
  have hH':=actual_complex_hamiltonian_eq hl special hls F hF x p hx hp hpn
  rw [hH] at hH'
  have hE : r*actualComplexPhi hl F s=1:=hH'
  have hY:=actual_complex_unit_velocity hl special hls F hF x y hx hy hu hs
  have hPd : HasDerivAt P (deriv P t) t :=
    ((actualPrimalMomentumAlongGeodesic F γ hγ).differentiable (by simp) t).hasDerivAt
  have hgd : HasDerivAt γ y t := (hγ.1.differentiable (by simp) t).hasDerivAt
  have hzero : (fun s=>dot (γ s) (P s))=fun _=>0 := by
    funext s
    obtain ⟨hs,hs',hs''⟩ := hγ.2.1 s
    exact (actualUnitMomentumLegendre F _ _ hs hs' hs'').1
  have hdiff := dotCurveDerivativeActual γ P t y (deriv P t) hgd hPd
  rw [hzero] at hdiff
  have hrel := hdiff.unique (hasDerivAt_const t (0:ℝ))
  change dot y p+dot x (deriv P t)=0 at hrel
  have hZ : Tangent x Z := by
    change dot x (deriv P t-((-c*r) • x+b • cVertical p))=0
    rw [dotSubRight,dotAddRight,dotSmulRight,dotSmulRight,show dot x x=1 from hx,
      dotSwapActual x (cVertical p),cVertical_skew]
    rw [dotSwapActual y p,hpy] at hrel
    have hB:dot p (cVertical x)=s*r:=by unfold s complexMomentumParameter;field_simp [hR.ne'];rfl
    rw [hB]
    unfold c b complexProfileC
    nlinarith
  obtain ⟨C,q₀,hq₀,hX₀⟩ := hAtlas x hx
  have ht : x∈C.X '' C.U := ⟨q₀,hq₀,hX₀⟩
  let q := fun s=>C.Y (γ s)
  let v := deriv q t
  have hq := geodesicChartVelocity F C γ hγ t ht
  have hbase : C.X (q t)=x := C.rightInverse _ ht
  have hvel : fderiv ℝ C.X (q t) v=y := hq.2.2.1
  have hqd := (hq.2.1.differentiableAt (by simp)).hasDerivAt
  have hds : ContDiffAt ℝ (⊤ : ℕ∞) (deriv q) t := (hq.2.1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  have hqdd := (hds.differentiableAt (by simp)).hasDerivAt
  have hEL := actualChartEulerLagrange F C q t hq.1 hq.2.2.2 hqd hqdd (hγ.2.2 C t ht)
  obtain ⟨V,hV,himage⟩ := C.relativelyOpen
  have htV : γ t∈V := by rw [himage] at ht;exact ht.1
  have hnear : ∀ᶠ s in nhds t,γ s∈C.X '' C.U := by
    filter_upwards [hγ.1.continuous.continuousAt.eventually (hV.mem_nhds htV)] with s hs
    rw [himage];exact ⟨hs,(hγ.2.1 s).1⟩
  have htest : ∀ i,dot Z (fderiv ℝ C.X (q t) (localBasis i))=0 := by
    intro i
    let B := fun s=>fderiv ℝ C.X (q s) (localBasis i)
    let B' := ((fderiv ℝ (fderiv ℝ C.X) (q t)) v) (localBasis i)
    have hC := C.smoothX.contDiffAt (C.openU.mem_nhds hq.1)
    have hBd : HasDerivAt B B' t := by
      have h := (hC.fderiv_right (m := (⊤ : ℕ∞)) (by simp) |>.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hqd
      simpa [B,B',v] using h.clm_apply (hasDerivAt_const t (localBasis i))
    have hd := dotCurveDerivativeActual P B t (deriv P t) B' hPd hBd
    have he : (fun s=>dY (chartEnergy F C) (q s) (deriv q s) i)
        =ᶠ[nhds t](fun s=>dot (P s) (B s)) := by
      filter_upwards [hnear] with s hs
      have hqs := geodesicChartVelocity F C γ hγ s hs
      have hb : C.X (q s)=γ s := C.rightInverse _ hs
      have hbT : Tangent (γ s) (B s) := by
        rw [←hb];exact C.tangentImage _ hqs.1 _
      rw [show dot (P s) (B s)=_ from primalMomentumPairing F _ _ _ (hγ.2.1 s).1 hbT]
      have hY := chartEnergyFirstDerivative F C (q s) (deriv q s) hqs.1 hqs.2.2.2
      unfold dY
      rw [hY]
      change fderiv ℝ (energy F.F (C.X (q s))) (fderiv ℝ C.X (q s) (deriv q s)) (B s)=_
      rw [hb,hqs.2.2.1]
    have hEq := hd.unique ((hEL i).congr_of_eventuallyEq he.symm)
    have hBase := actualComplexChartBaseDerivative hl special hls F hF C (q t) v hq.1
      (by rw [hbase,hvel];exact hu) (by rw [hbase,hvel];exact hs) i
    have hsym := (hC.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))).isSymmSndFDerivAt (by simp) (localBasis i) v
    rw [hbase,hvel,hsym] at hBase
    change dot (deriv P t) (B t)+dot p B'=dX (chartEnergy F C) _ _ _ at hEq
    change dX (chartEnergy F C) _ _ _=dot p (B'-b • cVertical (B t)) at hBase
    rw [dotSubRight,dotSmulRight] at hBase
    have hBt : dot x (B t)=0 := by
      rw [←hbase];exact C.tangentImage _ hq.1 _
    change dot (deriv P t-((-c*r) • x+b • cVertical p)) (B t)=0
    rw [dotSubLeft,dotAddLeft,dotSmulLeft,dotSmulLeft,cVertical_skew p (B t),hBt,mul_zero,zero_add]
    linarith
  obtain ⟨a,ha,_⟩ := C.tangentBijective (q t) hq.1 Z (by rw [hbase];exact hZ)
  let L : Vec (CIndex l) →L[ℝ] ℝ := ∑ i,Z i • ContinuousLinearMap.proj i
  have hL : ∀ u,L u=dot Z u := by
    intro u
    simp [L,dot,ContinuousLinearMap.sum_apply,smul_eq_mul]
  have hlin := derivativeCoordinateExpansion (L.comp (fderiv ℝ C.X (q t))) a
  have hself : dot Z Z=0 := by
    nth_rw 2 [←ha]
    change dot Z (fderiv ℝ C.X (q t) a)=0
    rw [←hL]
    change (L.comp (fderiv ℝ C.X (q t))) a=0
    rw [hlin]
    apply Finset.sum_eq_zero
    intro i hi
    change a i*L (fderiv ℝ C.X (q t) (localBasis i))=0
    rw [hL,htest,mul_zero]
  exact sub_eq_zero.mp (roundDotSelfZero Z hself)


end
end HomogeneousRanders
