import HomogeneousRanders.ActualMixedSquashedCoefficients

/-! The tested curvature identity in the actual original
quaternionic norm. The phase comes from the genuine normalized
mixed dynamics, the angular field is the actual Killing Jacobi
field, and the correction limit uses only the local continuity
of D at the original initial covector. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped ContDiff

theorem actualMixedTestedCurvatureAtAxis {k : ℕ} (hk : 2≤k)
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (hscalar : ∀ v : Vec (Fin 3),dot v v<1→∃ d : ℝ,mixedD hk F v=d • (1:Matrix (Fin 3) (Fin 3) ℝ))
    (hflags : ∀ x p e v,QuaternionicMixedParameters x p e v→
      ∀ ξ,Q4.Imaginary ξ→Q4.sqNorm ξ=1→MixedFlagValue F x p e ξ 1)
    (v : Vec (Fin 3)) (hv : dot v v<1) (d : ℝ)
    (hDscalar : mixedD hk F v=d • (1:Matrix (Fin 3) (Fin 3) ℝ)) :
    1=(phiC hk F v)^2*(1-3*phiC hk F v*d*(1-dot v v)) := by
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
  let ξ := imag3 (localBasis (0:Fin 3))
  have hξ : Q4.Imaginary ξ := imag3Imaginary _
  have hξ1 : Q4.sqNorm ξ=1 := by rw [imag3Norm,localBasisUnit]
  let J := fun t=>qIsotropyField (fromReal e) ξ (γ t)
  let M := fun t=>fibreHessian F.F (γ t) (deriv γ t) (J t) (J t)
  let E := fun t=>dot (matrixAct (D t) (imagCoordinates (Q4.mul (Q4.mul (Q4.conj (b t)) ξ) (b t))))
    (imagCoordinates (Q4.mul (Q4.mul (Q4.conj (b t)) ξ) (b t)))
  let H₀ := support F.F x p
  let g := c*(1-Q4.sqNorm V)/H₀
  have hH₀ : 0<H₀ := supportPositiveAtTangent F x p hx hp hpN (supportSetsBounded F x p hx hp hpN p)
  have hc : 0<c := actualMixedCPositive hk F hF _ (by rwa [hpv])
  have hg : H₀*g=c*(1-Q4.sqNorm V) := by unfold g;field_simp [hH₀.ne']
  obtain ⟨hMs,hM0,hM1,hM2,hM3,hM4⟩ := actualMixedTestedFlagJet hk F hF hAtlas x p e y V ξ 1 γ hγ hm hy hγ0 hγd (hflags x p e V hm ξ hξ hξ1)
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
    unfold c
    rw [hpv]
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
  have hcv : phiC hk F (imagCoordinates V)=c := by
    unfold c momentCoordinates
    rw [hpV]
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
    rw [hD0,hDscalar,matrixActSmulActual,matrixActOne,dotSmulLeft,imagCoordinatesNorm ξ hξ,hξ1,mul_one]
  rw [hU] at hE
  have hμ4 : μ^4*d=d*(1-Q4.sqNorm V)^2*c^4 := by
    unfold μ
    rw [mul_pow,show (Real.sqrt (1-Q4.sqNorm V))^4=((Real.sqrt (1-Q4.sqNorm V))^2)^2 by ring,Real.sq_sqrt (sub_nonneg.mpr hVn.le)]
    ring
  rw [hμ4] at hE
  have hh := actualMixedNormFourthCoefficient M H₀ c d (Q4.sqNorm V) g 1 hH₀ hc hVn hg
    hMs hM0 hM1 hM2 hM3 hM4 E hE (Filter.Eventually.of_forall hG)
  rwa [show Q4.sqNorm V=dot v v by unfold V;rw [imag3Norm],show c=phiC hk F v by unfold c;rw [hpv]] at hh

theorem actualMixedFlagUnitGoal : MixedFlagUnitGoal := by
  intro k hk F hF hflags
  have hscalar := actualMixedFlagEqualityDScalar hk F hF (fun x p e v hm=>⟨1,hflags x p e v hm⟩)
  obtain ⟨a,τ,ha,haτ,hw,hφ⟩ := actualSquashedClosedProfile hk F hF hscalar
  have hK : ∀ r : ℝ,0 < r → r < 1 → 
      a^2/(a+τ*r^2)*(1+3*τ*(1-r^2)/(a+τ))=1 := by
    intro r hr hr1
    let ψ := Real.sqrt (a+τ*r^2)
    let v := r • localBasis (0:Fin 3)
    obtain ⟨hc,hd⟩ := actualSquashedAxisCoefficients hk F hF hscalar a τ ha haτ hφ r hr hr1
    have hq : dot v v=r^2 := by unfold v;rw [dotSmulLeft,dotSmulRight,localBasisUnit,mul_one];ring
    have hpos : 0<a+τ*r^2 := by
      have h := mul_pos ha (show 0<1-r^2 by nlinarith)
      have h' := mul_nonneg haτ.le (sq_nonneg r)
      nlinarith
    have hC := actualMixedTestedCurvatureAtAxis hk F hF hscalar hflags v (actualRadialAxisInside r hr hr1) _ hd
    rw [hq] at hC
    rw [←actualSquashedCurvatureSubstitution a τ r ψ _ _ ha haτ (Real.sqrt_pos.mpr hpos)
      (Real.sq_sqrt hpos.le) hc rfl]
    exact hC.symm
  obtain ⟨ha1,ht0⟩ := actualSquashedUnitCurvatureParameters a τ ha haτ hK
  let w := imag3 (phiGrad hk F 0)
  apply quaternionicConclusionFromUnitFormula (by omega : 1≤k) F w (imag3Imaginary _)
  intro x p hx hp hpp
  have hvm : dot (momentCoordinates x p) (momentCoordinates x p)≤1 := by
    unfold momentCoordinates
    rw [imagCoordinatesNorm _ (qMomentImaginary x p hp)]
    exact unitMomentBound x p hx hpp
  rw [actualUnitSupportOrbitFormula hk F hF x p hx hp hpp]
  change phiFromSupport hk F (momentCoordinates x p)=_
  rw [hφ _ hvm,ha1,ht0,zero_mul,add_zero,Real.sqrt_one,←qMomentPairingActual]
  rw [dotSwapActual]
  simp [momentCoordinates,dot,imagCoordinates,w,imag3,Q4.ip,Fin.sum_univ_succ,add_assoc]

end
end HomogeneousRanders
