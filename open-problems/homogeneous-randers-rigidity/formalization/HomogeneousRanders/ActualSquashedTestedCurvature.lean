import HomogeneousRanders.ActualSquashedProfileConverse

/-! Actual mixed curvature value for arbitrary physical tested
directions under scalar D. The derivation uses the complete
geodesic phase, constant round momentum magnitude and radial c,
the true original norm Jacobi fourth jet and correction limit.
It gives the converse value of the local mixed-flag proposition. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped ContDiff

theorem actualMixedOneFlagCurvature {k : ℕ} (hk : 2≤k)
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (hscalar : ∀ v : Vec (Fin 3),dot v v<1→∃ d : ℝ,mixedD hk F v=d • (1:Matrix (Fin 3) (Fin 3) ℝ))
    (x p e : Vec (QIndex k)) (V ξ : Q4) (hm : QuaternionicMixedParameters x p e V)
    (K d : ℝ) (hTest : MixedFlagValue F x p e ξ K)
    (hd : mixedD hk F (momentCoordinates x p)=d • (1:Matrix (Fin 3) (Fin 3) ℝ)) :
    let c := phiC hk F (momentCoordinates x p)
    K=c^2*(1-3*c*d*(1-Q4.sqNorm V)) := by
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
  have hξ : Q4.Imaginary ξ := hTest.1
  have hξ1 : Q4.sqNorm ξ=1 := hTest.2.1
  let J := fun t=>qIsotropyField (fromReal e) ξ (γ t)
  let M := fun t=>fibreHessian F.F (γ t) (deriv γ t) (J t) (J t)
  let E := fun t=>dot (matrixAct (D t) (imagCoordinates (Q4.mul (Q4.mul (Q4.conj (b t)) ξ) (b t))))
    (imagCoordinates (Q4.mul (Q4.mul (Q4.conj (b t)) ξ) (b t)))
  let H₀ := support F.F x p
  let g := c*(1-Q4.sqNorm V)/H₀
  have hH₀ : 0<H₀ := supportPositiveAtTangent F x p hx hp hpN (supportSetsBounded F x p hx hp hpN p)
  have hc : 0<c := actualMixedCPositive hk F hF _ hv
  have hg : H₀*g=c*(1-Q4.sqNorm V) := by unfold g;field_simp [hH₀.ne']
  obtain ⟨hMs,hM0,hM1,hM2,hM3,hM4⟩ := actualMixedTestedFlagJet hk F hF hAtlas x p e y V ξ K γ hγ hm hy hγ0 hγd hTest
  let R := fun t=>roundLength (primalMomentum F (γ t) (deriv γ t))
  let z := fun t=>(R t)⁻¹ • momentCoordinates (γ t) (primalMomentum F (γ t) (deriv γ t))
  have hvtz : ∀ t,vt t=z t := fun t=>momentCoordinatesRealScale _ _ _
  have hins : dot (z 0) (z 0)<1 := by rw [←hvtz 0,hv0];exact hv
  obtain ⟨hconst,hinsall,hRconst⟩ := actualMixedInvariantRegion hk F hF m hAtlas γ hγ hins
  change ∀ t, dot (z t) (z t)=dot (z 0) (z 0) at hconst
  change ∀ t, R t=R 0 at hRconst
  have hvtconst : ∀ t,dot (vt t) (vt t)=dot v v := by
    intro t
    rw [hvtz t,hconst t,←hvtz 0,hv0]
  have hinsall' : ∀ t,dot (vt t) (vt t)<1 := fun t=>by rw [hvtconst t];exact hv
  have hct : ∀ t,phiC hk F (vt t)=c := fun t=>by
    change phiC hk F (vt t)=phiC hk F v
    exact (phiCEqualRadiusActual hk F hF hscalar v (vt t) hv (hvtconst t)).symm
  have hR : ∀ t,0<R t := fun t=>roundLengthPositive _ (actualUnitMomentumNonzero F _ _
    (hγ.2.1 t).1 (hγ.2.1 t).2.1 (hγ.2.1 t).2.2)
  have hHeq : ∀ t,H t=(R t)⁻¹ := by
    intro t
    have ht := hγ.2.1 t
    have hm := actualUnitMomentumLegendre F _ _ ht.1 ht.2.1 ht.2.2
    have hn := actualUnitMomentumNonzero F _ _ ht.1 ht.2.1 ht.2.2
    unfold H P roundUnitMomentum
    rw [supportHomogeneousPositive F _ _ _ (inv_pos.mpr (hR t)) ht.1 hm.1 hn,hm.2.1,mul_one]
  have hH0 : H 0=H₀ := by
    unfold H H₀ P
    rw [hγ0,hγd,actualRoundMomentumOfDualVelocity F x p y hx hp hpp hy]
  have hH : ∀ t,H t=H₀ := by intro t;rw [hHeq t,hRconst t,←hHeq 0,hH0]
  obtain ⟨q,hq0,hqn,hcurve⟩ := actualMixedPhaseWithAtlas hk F hF hAtlas hscalar γ x p e y V hγ hm hy hγ0 hγd
  have hcv : phiC hk F (imagCoordinates V)=c := by unfold c momentCoordinates;rw [←hpV]
  have hbn : ∀ t,Q4.sqNorm (b t)=(1-Q4.sqNorm V)*Real.sin (c*t)^2 := by
    intro t
    unfold b
    rw [hcurve t,hcv,actualMixedLineMomentPhase x p e V hm c t (q t),qScaleNormSquare,hqn t,mul_one]
    rw [mul_pow,Real.sq_sqrt (sub_nonneg.mpr hVn.le)]
  have hnormal : ∀ t,dot (P t) (J t)=0 :=
    fun t=>actualIsotropyNormalMomentum F hF m hAtlas (fromReal e) hee γ hγ hb0 ξ hξ t
  have hG : ∀ t,H₀*M t=c⁻¹*(1-Q4.sqNorm V)*Real.sin (c*t)^2+E t := by
    intro t
    have htU := hγ.2.1 t
    obtain ⟨hPt,hPp,hPD⟩ := actualRoundUnitMomentumDualVelocity F _ _ htU.1 htU.2.1 htU.2.2
    have hh := actualMixedKillingGram hk F hF (fromReal e) hee (γ t) (P t) (deriv γ t)
      htU.1 hPt hPp hPD ξ ξ (qIsotropyFieldTangent _ _ hξ _) (qIsotropyFieldTangent _ _ hξ _)
      (hnormal t) (hnormal t) (hinsall' t)
    change H t*M t=(phiC hk F (vt t))⁻¹*Q4.sqNorm (b t)*Q4.ip ξ ξ+E t at hh
    rw [hH t,hct t,hbn t,←Q4.sqNorm,hξ1,mul_one] at hh
    linarith
  have hE := actualMixedCorrectionQuotient b μ ξ D hDc hb0 hbD hbs
  have hU : dot (matrixAct (D 0) (imagCoordinates ξ)) (imagCoordinates ξ)=d := by
    rw [hD0,hd,matrixActSmulActual,matrixActOne,dotSmulLeft,imagCoordinatesNorm ξ hξ,hξ1,mul_one]
  rw [hU] at hE
  have hμ4 : μ^4*d=d*(1-Q4.sqNorm V)^2*c^4 := by
    unfold μ
    rw [mul_pow,show (Real.sqrt (1-Q4.sqNorm V))^4=((Real.sqrt (1-Q4.sqNorm V))^2)^2 by ring,Real.sq_sqrt (sub_nonneg.mpr hVn.le)]
    ring
  rw [hμ4] at hE
  have hh := actualMixedNormFourthCoefficient M H₀ c d (Q4.sqNorm V) g K hH₀ hc hVn hg
    hMs hM0 hM1 hM2 hM3 hM4 E hE (Filter.Eventually.of_forall hG)
  exact hh

/-- Converse for a metric with the actual original squashed support,
in all physical mixed directions, not just a radial axis. -/
theorem actualSquashedSupportTestedCurvature {k : ℕ} (hk : 2≤k)
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (a τ : ℝ) (ha : 0<a) (haτ : 0<a+τ)
    (w : Q4) (hw : Q4.Imaginary w)
    (hW : ∀ x p,OnSphere x→Tangent x p→support F.F x p=
      Real.sqrt (a*dot p p+τ*Q4.sqNorm (qHerm (fromReal x) (fromReal p)))+dot p (rightAct x w))
    (x p e : Vec (QIndex k)) (V ξ : Q4) (hm : QuaternionicMixedParameters x p e V)
    (K : ℝ) (hTest : MixedFlagValue F x p e ξ K) :
    K=a^2/(a+τ*Q4.sqNorm V)*(1+3*τ*(1-Q4.sqNorm V)/(a+τ)) := by
  have _him := hw
  let x₀ := baseX (by omega : 1≤k)
  have hx₀ : OnSphere x₀ := quaternionicBaseXUnit _
  let w₀ := imagCoordinates w
  have hφ : ∀ v : Vec (Fin 3),dot v v<1→
      phiFromSupport hk F v=Real.sqrt (a+τ*dot v v)+dot w₀ v := by
    intro v hv
    let V₀ := imag3 v
    let p₀ := mixedRepresentative hk V₀
    have hp₀ : Tangent x₀ p₀ := by
      change dot x₀ p₀=0
      rw [←qHermRealPart,mixedRepresentativeMoment];exact imag3Imaginary v
    have hpp₀ : dot p₀ p₀=1 := mixedRepresentativeUnit hk V₀ (by rw [imag3Norm];exact hv.le)
    rw [show phiFromSupport hk F v = support F.F x₀ p₀ by simp only [p₀,V₀,mixedRepresentative,imag3Norm,phiFromSupport,x₀]]
    rw [hW x₀ p₀ hx₀ hp₀,hpp₀,mul_one,mixedRepresentativeMoment,imag3Norm,←qMomentPairingActual,mixedRepresentativeMoment]
    have hp : Q4.ip V₀ w=dot w₀ v := by
      unfold w₀ V₀ imag3 imagCoordinates dot Q4.ip
      rw [Fin.sum_univ_three];simp;ring
    rw [hp]
  have hscalar : ∀ v : Vec (Fin 3),dot v v<1→∃ d : ℝ,mixedD hk F v=d • (1:Matrix (Fin 3) (Fin 3) ℝ) :=
    fun v hv=>⟨_,(actualSquashedProfileCorrection hk F hF a τ ha haτ w₀ hφ v hv).2⟩
  let v := momentCoordinates x p
  have hq : dot v v=Q4.sqNorm V := by
    unfold v momentCoordinates
    rw [←hm.2.2.2.1,imagCoordinatesNorm V hm.2.2.2.2.1]
  have hv : dot v v<1 := hq.trans_lt hm.2.2.2.2.2.1
  let ψ := Real.sqrt (a+τ*dot v v)
  obtain ⟨hc,hd⟩ := actualSquashedProfileCorrection hk F hF a τ ha haτ w₀ hφ v hv
  have hK := actualMixedOneFlagCurvature hk F hF hscalar x p e V ξ hm K _ hTest hd
  have hpos := actualSquashedRadialPositive a τ (dot v v) ha haτ (roundDotSelfNonneg v) hv
  have hψ : 0<ψ := Real.sqrt_pos.mpr hpos
  have hψ2 : ψ^2=a+τ*dot v v := Real.sq_sqrt hpos.le
  have he := actualSquashedCurvatureSubstitution a τ (Real.sqrt (dot v v)) ψ _ _ ha haτ hψ
    (by rw [Real.sq_sqrt (roundDotSelfNonneg v)];exact hψ2) hc rfl
  rw [Real.sq_sqrt (roundDotSelfNonneg v)] at he
  rw [hK,←hq]
  exact he

end
end HomogeneousRanders
