import HomogeneousRanders.ActualComplexMomentumEquation
import HomogeneousRanders.ActualMixedInvariantRegion

namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

theorem actual_complex_conserved_rates {l d:ℕ} (hl:2≤l) (special:Bool) (hls:special=true→3≤l)
    (F:SphereMetric (CIndex l)) (hF:ComplexStandardInvariant special F) (hAtlas:HasAtlas (ι:=CIndex l) d)
    (γ:ℝ→Vec (CIndex l)) (hγ:UnitGeodesic d F γ) (t:ℝ)
    (hs:|complexMomentumParameter (γ t) (primalMomentum F (γ t) (deriv γ t))|<1):
    let P:=fun r=>primalMomentum F (γ r) (deriv γ r)
    let R:=fun r=>roundLength (P r)
    let s:=fun r=>complexMomentumParameter (γ r) (P r)
    HasDerivAt R 0 t ∧ HasDerivAt s 0 t:=by
  let P:=fun r=>primalMomentum F (γ r) (deriv γ r)
  let R:=fun r=>roundLength (P r)
  let s:=fun r=>complexMomentumParameter (γ r) (P r)
  let c:=complexProfileC hl F (s t)
  let b:=deriv (actualComplexPhi hl F) (s t)
  obtain ⟨hx,hy,hu⟩:=hγ.2.1 t
  have hp: Tangent (γ t) (P t):=(actualUnitMomentumLegendre F _ _ hx hy hu).1
  have hpn:=actualUnitMomentumNonzero F _ _ hx hy hu
  have hR:=roundLengthPositive (P t) hpn
  have hY:=actual_complex_unit_velocity hl special hls F hF (γ t) (deriv γ t) hx hy hu hs
  have hP:=actualComplexAmbientMomentumEquation hl special hls F hF hAtlas γ hγ t hs
  change deriv γ t=(c/R t) • P t+b • cVertical (γ t) at hY
  change deriv P t=(-c*R t) • γ t+b • cVertical (P t) at hP
  have hgd:HasDerivAt γ ((c/R t) • P t+b • cVertical (γ t)) t:=by rw [←hY];exact (hγ.1.differentiable (by simp) t).hasDerivAt
  have hpd:HasDerivAt P ((-c*R t) • γ t+b • cVertical (P t)) t:=by
    rw [←hP];exact ((actualPrimalMomentumAlongGeodesic F γ hγ).differentiable (by simp) t).hasDerivAt
  have hdot:=dotCurveDerivativeActual P P t _ _ hpd hpd
  have hdot0:HasDerivAt (fun r=>dot (P r) (P r)) 0 t:=by
    convert hdot using 1
    rw [dotAddLeft,dotAddRight,dotSmulLeft,dotSmulLeft,dotSmulRight,dotSmulRight,
      hp,dotSwapActual (P t) (γ t),hp,cVertical_orthogonal,dotSwapActual (cVertical (P t)) (P t),cVertical_orthogonal]
    ring
  have hRd:HasDerivAt R 0 t:=by simpa [R,roundLength] using hdot0.sqrt (roundDotSelfPositive _ hpn).ne'
  have hJ:=cVerticalLinear.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hgd
  have hM:=dotCurveDerivativeActual P (fun r=>cVertical (γ r)) t _ _ hpd hJ
  have hMd:HasDerivAt (fun r=>dot (P r) (cVertical (γ r))) 0 t:=by
    convert hM using 1
    change 0=dot ((-c*R t) • γ t+b • cVertical (P t)) (cVertical (γ t))+
      dot (P t) (cVertical ((c/R t) • P t+b • cVertical (γ t)))
    rw [show cVertical ((c/R t) • P t+b • cVertical (γ t))=
      (c/R t) • cVertical (P t)+b • cVertical (cVertical (γ t)) by
        change cVerticalLinear _=_;rw [map_add,map_smul,map_smul];rfl,cVertical_square]
    rw [dotAddLeft,dotAddRight,dotSmulLeft,dotSmulLeft,dotSmulRight,dotSmulRight,cVertical_preserves_dot,
      cVertical_orthogonal,cVertical_orthogonal,dotSwapActual (P t) (γ t),hp]
    have hn : dot (P t) (-γ t) = -dot (P t) (γ t) := by simp [dot,Finset.sum_neg_distrib]
    rw [hn,dotSwapActual (P t) (γ t),hp]; ring
  exact ⟨hRd,by simpa [s,complexMomentumParameter] using hMd.div hRd hR.ne'⟩

theorem actual_complex_invariant_region {l d:ℕ} (hl:2≤l) (special:Bool) (hls:special=true→3≤l)
    (F:SphereMetric (CIndex l)) (hF:ComplexStandardInvariant special F) (hAtlas:HasAtlas (ι:=CIndex l) d)
    (γ:ℝ→Vec (CIndex l)) (hγ:UnitGeodesic d F γ)
    (hs:|complexMomentumParameter (γ 0) (primalMomentum F (γ 0) (deriv γ 0))|<1):
    let P:=fun r=>primalMomentum F (γ r) (deriv γ r)
    let R:=fun r=>roundLength (P r)
    let s:=fun r=>complexMomentumParameter (γ r) (P r)
    (∀ t,|s t|<1) ∧ (∀ t,R t=R 0) ∧ (∀ t,s t=s 0):=by
  let P:=fun r=>primalMomentum F (γ r) (deriv γ r)
  let R:=fun r=>roundLength (P r)
  let s:=fun r=>complexMomentumParameter (γ r) (P r)
  have hPc:Continuous P:=(actualPrimalMomentumAlongGeodesic F γ hγ).continuous
  have hRc:Continuous R:=roundLengthContinuous.comp hPc
  have hRn:∀ t,R t≠0:=fun t=>ne_of_gt (roundLengthPositive _ (actualUnitMomentumNonzero F _ _ (hγ.2.1 t).1 (hγ.2.1 t).2.1 (hγ.2.1 t).2.2))
  have hM:Continuous (fun t=>dot (P t) (cVertical (γ t))):=by have hg : Continuous (fun t => cVertical (γ t)) := cVerticalLinear.toContinuousLinearMap.continuous.comp hγ.1.continuous; unfold dot;fun_prop
  have hsc:Continuous s:=hM.div hRc hRn
  let g:=fun t=>(s t)^2
  have hconst:=locallyZeroDerivativeLevelGlobal g (hsc.pow 2) (by dsimp [g];nlinarith [abs_lt.mp hs])
    (fun t ht=>by
      have hi:|s t|<1:=abs_lt.mpr ⟨by dsimp [g] at ht;nlinarith,by dsimp [g] at ht;nlinarith⟩
      simpa [g] using (actual_complex_conserved_rates hl special hls F hF hAtlas γ hγ t hi).2.pow 2)
  have hi:∀ t,|s t|<1:=by
    intro t
    have H:=hconst t
    dsimp [g] at H
    exact abs_lt.mpr ⟨by nlinarith [abs_lt.mp hs],by nlinarith [abs_lt.mp hs]⟩
  exact ⟨hi,fun t=>zeroDerivativeGlobal R (fun r=>(actual_complex_conserved_rates hl special hls F hF hAtlas γ hγ r (hi r)).1) t 0,
    fun t=>zeroDerivativeGlobal s (fun r=>(actual_complex_conserved_rates hl special hls F hF hAtlas γ hγ r (hi r)).2) t 0⟩

theorem actual_complex_normalized_dynamics {l d:ℕ} (hl:2≤l) (special:Bool) (hls:special=true→3≤l)
    (F:SphereMetric (CIndex l)) (hF:ComplexStandardInvariant special F) (hAtlas:HasAtlas (ι:=CIndex l) d)
    (γ:ℝ→Vec (CIndex l)) (hγ:UnitGeodesic d F γ)
    (hs:|complexMomentumParameter (γ 0) (primalMomentum F (γ 0) (deriv γ 0))|<1):
    let P:=fun r=>primalMomentum F (γ r) (deriv γ r)
    let N:=fun r=>roundUnitMomentum F (γ r) (deriv γ r)
    let s:=complexMomentumParameter (γ 0) (P 0)
    let c:=complexProfileC hl F s
    let b:=deriv (actualComplexPhi hl F) s
    ∀ t,HasDerivAt γ (c • N t+b • cVertical (γ t)) t ∧
      HasDerivAt N ((-c) • γ t+b • cVertical (N t)) t:=by
  let P:=fun r=>primalMomentum F (γ r) (deriv γ r)
  let N:=fun r=>roundUnitMomentum F (γ r) (deriv γ r)
  let R:=fun r=>roundLength (P r)
  let s:=fun r=>complexMomentumParameter (γ r) (P r)
  let c:=complexProfileC hl F (s 0)
  let b:=deriv (actualComplexPhi hl F) (s 0)
  obtain ⟨hi,hR,hs0⟩:=actual_complex_invariant_region hl special hls F hF hAtlas γ hγ hs
  change ∀ t, R t = R 0 at hR
  change ∀ t, s t = s 0 at hs0
  have hN:N=fun t=>(R 0)⁻¹ • P t:=by funext t;change (R t)⁻¹ • P t=_;rw [hR t]
  dsimp only
  intro t
  obtain ⟨hx,hy,hu⟩:=hγ.2.1 t
  have hY:=actual_complex_unit_velocity hl special hls F hF (γ t) (deriv γ t) hx hy hu (hi t)
  change deriv γ t=(complexProfileC hl F (s t)/R t) • P t+deriv (actualComplexPhi hl F) (s t) • cVertical (γ t) at hY
  rw [hs0 t,hR t,div_eq_mul_inv,←smul_smul,←show N t=(R 0)⁻¹ • P t from congrFun hN t] at hY
  have hP:=actualComplexAmbientMomentumEquation hl special hls F hF hAtlas γ hγ t (hi t)
  change deriv P t=(-complexProfileC hl F (s t)*R t) • γ t+deriv (actualComplexPhi hl F) (s t) • cVertical (P t) at hP
  rw [hs0 t,hR t] at hP
  have hD:HasDerivAt P ((-c*R 0) • γ t+b • cVertical (P t)) t:=by rw [←hP];exact ((actualPrimalMomentumAlongGeodesic F γ hγ).differentiable (by simp) t).hasDerivAt
  have hND:=hD.const_smul (R 0)⁻¹
  change N = (R 0)⁻¹ • P at hN
  rw [←hN] at hND
  change N = fun t => (R 0)⁻¹ • P t at hN
  have hr:0<R 0:=roundLengthPositive _ (actualUnitMomentumNonzero F _ _ (hγ.2.1 0).1 (hγ.2.1 0).2.1 (hγ.2.1 0).2.2)
  have H:(R 0)⁻¹ • ((-c*R 0) • γ t+b • cVertical (P t))=(-c) • γ t+b • cVertical (N t):=by
    rw [smul_add,smul_smul,smul_smul,hN,show cVertical ((R 0)⁻¹ • P t)=(R 0)⁻¹ • cVertical (P t) by exact cVerticalLinear.map_smul _ _,
      smul_smul]
    congr 1 <;> congr 1
    · field_simp [hr.ne']
    · ring
  exact ⟨by rw [←hY];exact (hγ.1.differentiable (by simp) t).hasDerivAt,by rwa [H] at hND⟩

end
end HomogeneousRanders
