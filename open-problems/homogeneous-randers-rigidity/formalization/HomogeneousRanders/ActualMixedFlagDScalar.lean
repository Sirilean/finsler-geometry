import HomogeneousRanders.ActualMixedCorrectionSymmetry
import HomogeneousRanders.ActualRoundSphereAtlas

/-! The real pointwise mixed flag test implies D scalarity. Two
unit imaginary isotropy fields have equal initial quadratic flag
curvature, so their actual norm difference divided by t⁴ tends to
zero. In the genuine Gram identity the scalar round part cancels;
the true horizontal quaternion derivative yields the other limit
μ⁴ times the difference of D quadratic readings. μ>0, hence the
unit quadratic form is constant and D symmetric implies scalar. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set

theorem derivSubNearZero (f g : ℝ→ℝ)
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    deriv (fun t=>f t-g t)=ᶠ[nhds 0] (fun t=>deriv f t-deriv g t) := by
  filter_upwards [(hf.of_le (m := 1) (by simp)).eventually (by simp), (hg.of_le (m := 1) (by simp)).eventually (by simp)] with t ht hu
  exact ((ht.differentiableAt le_rfl).hasDerivAt.sub (hu.differentiableAt le_rfl).hasDerivAt).deriv

theorem actualEqualFourJetsDifferenceQuotient (f g : ℝ→ℝ)
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (h0 : f 0=g 0) (h1 : deriv f 0=deriv g 0)
    (h2 : deriv (deriv f) 0=deriv (deriv g) 0)
    (h3 : deriv (deriv (deriv f)) 0=deriv (deriv (deriv g)) 0)
    (h4 : deriv (deriv (deriv (deriv f))) 0=deriv (deriv (deriv (deriv g))) 0) :
    Tendsto (fun t=>(f t-g t)/t^4) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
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
  rw [e4.eq_of_nhds,h4,sub_self,zero_div] at hh
  exact hh

theorem actualMixedFlagEqualityDScalar {k : ℕ} (hk : 2≤k)
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (hflags : ∀ x p e v,QuaternionicMixedParameters x p e v →
      ∃ K,∀ ξ,Q4.Imaginary ξ→Q4.sqNorm ξ=1→MixedFlagValue F x p e ξ K) :
    ∀ v : Vec (Fin 3),dot v v<1→∃ d : ℝ,mixedD hk F v=d • (1:Matrix (Fin 3) (Fin 3) ℝ) := by
  intro v hv
  let x := baseX (by omega : 1≤k)
  let e := baseE hk
  let V := imag3 v
  let p := mixedRepresentative hk V
  have hx : OnSphere x := quaternionicBaseXUnit _
  have hpp : dot p p=1 := mixedRepresentativeUnit hk V (by rw [imag3Norm];exact hv.le)
  have hpN : p≠0 := by intro h;rw [h] at hpp;simp [dot] at hpp
  have hV : Q4.Imaginary V := imag3Imaginary v
  have hVn : Q4.sqNorm V<1 := by rwa [imag3Norm]
  have hpV : qHerm (fromReal x) (fromReal p)=V := mixedRepresentativeMoment hk V
  have hp : Tangent x p := by change dot x p=0;rw [←qHermRealPart,hpV];exact hV
  have hxe : qHerm (fromReal x) (fromReal e)=Q4.zero := qBasisOrthogonal hk
  have he : dot e e=1 := qBasisEUnit hk
  have hee : qHerm (fromReal e) (fromReal e)=Q4.one := qHermUnitFromSphere e he
  have hdecomp : p=rightAct x V+Real.sqrt (1-Q4.sqNorm V) • e := rfl
  have hm : QuaternionicMixedParameters x p e V := ⟨hx,hp,hpp,hpV.symm,hV,hVn,hxe,he,hdecomp⟩
  have hpv : momentCoordinates x p=v := by unfold momentCoordinates;rw [hpV];funext i;fin_cases i<;>simp [V,imag3,imagCoordinates]
  obtain ⟨κ,hκ⟩ := hflags x p e V hm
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
  have hμpos : 0<μ := mul_pos (actualMixedCPositive hk F hF _ (by rwa [hpv])) (Real.sqrt_pos.mpr (sub_pos.mpr hVn))
  have hvel := actualMixedHorizontalVelocity hk F hF x p e y V hx hp hpp hee hxe hy (by rwa [hpv]) hdecomp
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
  have hstate := actualMixedStateSmallTime F m γ hγ x p y hx hp hpp hy hγ0 hγd (by rwa [hpv])
  have hv0 : vt 0=v := hstate.2.1.trans hpv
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
  have hUnit : ∀ a d : Vec (Fin 3),dot a a=1→dot d d=1→
      dot (matrixAct (D 0) a) a=dot (matrixAct (D 0) d) d := by
    intro a d ha hd
    let ξ := imag3 a
    let η := imag3 d
    have hξ : Q4.Imaginary ξ := imag3Imaginary a
    have hη : Q4.Imaginary η := imag3Imaginary d
    have hξ1 : Q4.sqNorm ξ=1 := by rw [imag3Norm];exact ha
    have hη1 : Q4.sqNorm η=1 := by rw [imag3Norm];exact hd
    let J := fun t=>qIsotropyField (fromReal e) ξ (γ t)
    let K := fun t=>qIsotropyField (fromReal e) η (γ t)
    let M := fun t=>fibreHessian F.F (γ t) (deriv γ t) (J t) (J t)
    let N := fun t=>fibreHessian F.F (γ t) (deriv γ t) (K t) (K t)
    obtain ⟨hMs,hM0,hM1,hM2,hM3,hM4⟩ := actualMixedTestedFlagJet hk F hF hAtlas x p e y V ξ κ γ hγ hm hy hγ0 hγd (hκ ξ hξ hξ1)
    obtain ⟨hNs,hN0,hN1,hN2,hN3,hN4⟩ := actualMixedTestedFlagJet hk F hF hAtlas x p e y V η κ γ hγ hm hy hγ0 hγd (hκ η hη hη1)
    have hdiff := actualEqualFourJetsDifferenceQuotient M N hMs hNs
      (hM0.trans hN0.symm) (hM1.trans hN1.symm) (hM2.trans hN2.symm)
      (hM3.trans hN3.symm) (hM4.trans hN4.symm)
    have hlim0 : Tendsto (fun t=>H t*((M t-N t)/t^4)) l (nhds 0) := by
      simpa using (hHc.tendsto.mono_left nhdsWithin_le_nhds).mul hdiff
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
    have he := tendsto_nhds_unique (hlim0.congr' hEq) hlim
    have ha' : imagCoordinates ξ=a := by funext i;fin_cases i<;>simp [ξ,imag3,imagCoordinates]
    have hd' : imagCoordinates η=d := by funext i;fin_cases i<;>simp [η,imag3,imagCoordinates]
    rw [ha',hd'] at he
    have hnon : μ^4≠0 := pow_ne_zero _ hμpos.ne'
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show μ^4*(dot (matrixAct (D 0) a) a-dot (matrixAct (D 0) d) d)=0 by
      rw [mul_sub,←he])).resolve_left hnon
  rw [←hD0]
  exact symmetricMatrixScalarFromUnitQuadratic (by decide : 1≤3) (D 0)
    (by rw [hD0];exact actualMixedDSymmetric hk F hF v hv) hUnit

theorem actualMixedFlagRigidityGoal : MixedFlagRigidityGoal := by
  intro k hk F hF hflags
  exact actualSquashedSupportFromDScalar hk F hF (actualMixedFlagEqualityDScalar hk F hF hflags)

end
end HomogeneousRanders
