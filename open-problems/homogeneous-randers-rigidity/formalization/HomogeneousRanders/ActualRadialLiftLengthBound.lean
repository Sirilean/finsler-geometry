import HomogeneousRanders.ActualRadialExpLocalHomeomorph

/-! The original no-return lifting argument uses the *forward*
length inequality, valid for nonreversible metrics. Actual
radial derivative is the support pairing with the endpoint
unit velocity because the angular field is normal. The
genuine primal dual support inequality yields the desired
bound without any sign assumption on the radial derivative. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set

theorem actualUnitNormDerivativeLeGauge {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x y w : Vec ι) (hx : OnSphere x) (hy : Tangent x y)
    (hunit : F.F x y=1) (hw : Tangent x w) :
    fderiv ℝ (F.F x) y w≤F.F x w := by
  obtain ⟨hp,hH,hpair⟩ := actualUnitMomentumLegendre F x y hx hy hunit
  have h := primalSupportPairingBound F x (primalMomentum F x y) w hx hp
    (actualUnitMomentumNonzero F x y hx hy hunit) hw
  rw [hH,one_mul,primalMomentumPairing F x y w hx hw] at h
  rw [actualNormDerivativeAtUnit F x y w hx hy hunit hw,
    energyHessianEulerActual F x y w hx hy hw
      (by intro hy0;rw [hy0,F.zero x hx] at hunit;norm_num at hunit)]
  exact h

theorem actualRadialDerivativeEndpointPairing {n : ℕ} {F : SphereMetric (Fin (n+1))}
    {hAtlas : HasAtlas (ι:=Fin (n+1)) n}
    (P : ActualUnitFlowFamily F hAtlas) (x : Vec (Fin (n+1))) (hx : OnSphere x)
    (v w : collapseTangentSubmodule x) (hv : v.val≠0) :
    let r := F.F x v.val
    let z := (x,r⁻¹ • v.val)
    let X := (P.flow z r).1
    let Y := (P.flow z r).2
    fderiv ℝ (F.F X) Y
      (fderiv ℝ (fun v=>(actualRadialExp P x hx v).val) v w)=
      actualGaugeDerivative F x v.val w.val := by
  let r := F.F x v.val
  let y := r⁻¹ • v.val
  let z := (x,y)
  let γ := fun t=>(P.flow z t).1
  let a := actualGaugeDerivative F x v.val w.val
  let u := actualNormalizedAngularDerivative F x v.val w.val
  let J := fun t=>(actualFamilyVariation P z ((0:Vec (Fin (n+1))),u) t).1
  have hr : 0<r := F.positive _ _ hx v.property hv
  have hy : Tangent x y := by unfold Tangent y;rw [dotSmulRight,show dot x v.val=0 from v.property,mul_zero]
  have hy1 : F.F x y=1 := by unfold y;rw [F.posHomogeneous _ _ _ hx v.property (inv_pos.mpr hr),inv_mul_cancel₀ (ne_of_gt hr)]
  have hz : z∈finslerUnitTangentLocus F := ⟨hx,hy,hy1⟩
  obtain ⟨hu,hun⟩ := actualNormalizedAngularNormal F x v.val w.val hx v.property w.property hv
  obtain ⟨hJ,hJ0,hJd0,hJd⟩ := actualNormalAngularJacobi P x y u hx hy hu hy1 hun
  have hγ := P.geodesic z hz
  let X := (P.flow z r).1
  let Y := (P.flow z r).2
  have hunit := P.unitInvariant z hz r
  have hyne : Y≠0 := by intro h;have hh : F.F X Y=1 :=hunit.2.2;rw [h,F.zero _ hunit.1] at hh;norm_num at hh
  have htJ : Tangent X (J r) := (hJ.2.1 r).1
  have hJn := (hJ.2.1 r).2
  rw [hγ.2 r] at hJn
  have hJdF : fderiv ℝ (F.F X) Y (J r)=0 := by
    rw [actualNormDerivativeAtUnit F X Y (J r) hunit.1 hunit.2.1 hunit.2.2 htJ,hJn]
  have hYdF : fderiv ℝ (F.F X) Y Y=1 := by
    rw [actualNormDerivativeAtUnit F X Y Y hunit.1 hunit.2.1 hunit.2.2 hunit.2.1,
      energyHessianEulerActual F X Y Y hunit.1 hunit.2.1 hunit.2.1 hyne,
      energyEulerActual F X Y hunit.1 hunit.2.1 hyne]
    unfold energy
    rw [hunit.2.2]
    norm_num
  rw [actualRadialExpDifferentialFormula P x hx v w hv]
  change fderiv ℝ (F.F X) Y (a • Y+J r)=a
  rw [map_add,map_smul,hJdF,hYdF]
  simp

theorem actualRadialExpDerivativeGaugeLeForward {n : ℕ} {F : SphereMetric (Fin (n+1))}
    {hAtlas : HasAtlas (ι:=Fin (n+1)) n}
    (P : ActualUnitFlowFamily F hAtlas) (x : Vec (Fin (n+1))) (hx : OnSphere x)
    (v w : collapseTangentSubmodule x) (hv : v.val≠0) :
    actualGaugeDerivative F x v.val w.val≤F.F (actualRadialExp P x hx v).val
      (fderiv ℝ (fun v=>(actualRadialExp P x hx v).val) v w) := by
  let r := F.F x v.val
  let y := r⁻¹ • v.val
  let z := (x,y)
  have hr : 0<r := F.positive _ _ hx v.property hv
  have hy : Tangent x y := by unfold Tangent y;rw [dotSmulRight,show dot x v.val=0 from v.property,mul_zero]
  have hy1 : F.F x y=1 := by unfold y;rw [F.posHomogeneous _ _ _ hx v.property (inv_pos.mpr hr),inv_mul_cancel₀ (ne_of_gt hr)]
  have hz : z∈finslerUnitTangentLocus F := ⟨hx,hy,hy1⟩
  have hunit := P.unitInvariant z hz r
  have hxE : (actualRadialExp P x hx v).val=(P.flow z r).1 := by
    simp [actualRadialExp,actualBoundaryRadialFlowEndpoint,boundaryNormalize,hv,r,y,z]
  have ht := actualRadialExpDerivativeTangent P x hx v w hv
  rw [hxE] at ht ⊢
  rw [←actualRadialDerivativeEndpointPairing P x hx v w hv]
  exact actualUnitNormDerivativeLeGauge F _ _ _ hunit.1 hunit.2.1 hunit.2.2 ht

theorem actualLiftForwardLengthDerivative {n : ℕ} {F : SphereMetric (Fin (n+1))}
    {hAtlas : HasAtlas (ι:=Fin (n+1)) n}
    (P : ActualUnitFlowFamily F hAtlas) (x : Vec (Fin (n+1))) (hx : OnSphere x)
    (l : ℝ→collapseTangentSubmodule x) (c : ℝ→Vec (Fin (n+1))) (t : ℝ)
    (v w : collapseTangentSubmodule x) (hl0 : l t=v) (hv : v.val≠0)
    (hl : HasDerivAt l w t)
    (hEq : (fun s=>(actualRadialExp P x hx (l s)).val)=ᶠ[nhds t] c) :
    HasDerivAt (fun s=>F.F x (l s).val) (actualGaugeDerivative F x v.val w.val) t ∧
    actualGaugeDerivative F x v.val w.val≤F.F (c t) (deriv c t) := by
  let I := (collapseTangentSubmodule x).subtype.toContinuousLinearMap
  have hLv := I.hasFDerivAt.comp_hasDerivAt t hl
  have hF := (actualNormFibreSmooth F x v.val hx v.property hv).differentiableAt (by simp)
  have hF' := hF
  rw [←hl0] at hF'
  have hR := hF'.hasFDerivAt.comp_hasDerivAt t hLv
  have hE := (actualRadialExpSmoothAwayZero P x hx v hv).differentiableAt (by norm_num)
  have hE' := hE
  rw [←hl0] at hE'
  have hd := hE'.hasFDerivAt.comp_hasDerivAt t hl
  have hdc := hd.congr_of_eventuallyEq hEq.symm
  have hdd := hdc.deriv
  rw [hl0] at hR hdd
  refine ⟨hR,?_⟩
  have hP := actualRadialExpDerivativeGaugeLeForward P x hx v w hv
  rwa [hdd,←hEq.eq_of_nhds,hl0]

end
end HomogeneousRanders
