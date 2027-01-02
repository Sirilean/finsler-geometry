import HomogeneousRanders.ExplicitRadialQuaternionPhase

/-! The true normalized cotangent curve obeys the round-plus-phase
equations with one constant radial speed and explicit radial
phase coefficient. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem actualNormalizedMixedDynamics {k : ℕ}
    (hk : 2≤k) (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (hscalar : ∀ v : Vec (Fin 3), dot v v<1 →
      ∃ d : ℝ, mixedD hk F v=d • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (n : ℕ) (hAtlas : HasAtlas (ι:=QIndex k) n)
    (γ : ℝ → Vec (QIndex k)) (hγ : UnitGeodesic n F γ)
    (hinside : let p := roundUnitMomentum F (γ 0) (deriv γ 0)
      dot (momentCoordinates (γ 0) p) (momentCoordinates (γ 0) p)<1) :
    let N := fun r => roundUnitMomentum F (γ r) (deriv γ r)
    let V := fun r => qHerm (fromReal (γ r)) (fromReal (N r))
    let v := fun r => momentCoordinates (γ r) (N r)
    let c := phiC hk F (v 0)
    ∃ a : ℝ, ∃ ω : Q4, Q4.Imaginary ω ∧ (∀ t, Q4.Imaginary (V t)) ∧
      (∀ t, HasQDerivAt V (Q4.sub
        (Q4.mul (V t) (Q4.add ω (Q4.scale a (V t))))
        (Q4.mul (Q4.add ω (Q4.scale a (V t))) (V t))) t) ∧
      ∀ t, let ζ := Q4.add ω (Q4.scale a (V t))
        HasDerivAt γ (c • N t+rightAct (γ t) ζ) t ∧
        HasDerivAt N ((-c) • γ t+rightAct (N t) ζ) t := by
  let P := fun r => primalMomentum F (γ r) (deriv γ r)
  let R := fun r => roundLength (P r)
  let N := fun r => roundUnitMomentum F (γ r) (deriv γ r)
  let M := fun r => qHerm (fromReal (γ r)) (fromReal (P r))
  let V := fun r => qHerm (fromReal (γ r)) (fromReal (N r))
  let v := fun r => momentCoordinates (γ r) (N r)
  let v' := fun r => (R r)⁻¹ • momentCoordinates (γ r) (P r)
  let c := phiC hk F (v 0)
  have hv' : ∀ t, v t=v' t := fun t => momentCoordinatesRealScale (γ t) (P t) (R t)⁻¹
  have hins : dot (v' 0) (v' 0)<1 := by rwa [←hv' 0]
  obtain ⟨hvconst,hvm,hRconst⟩ := actualMixedInvariantRegion hk F hF n hAtlas γ hγ hins
  have hvm' : ∀ t, dot (v t) (v t)<1 := fun t => by rw [hv' t]; exact hvm t
  have hvconst' : ∀ t, dot (v t) (v t)=dot (v 0) (v 0) := by
    intro t
    rw [hv' t,hv' 0,hvconst t]
  have hV : ∀ t, Q4.Imaginary (V t) := by
    intro t
    obtain ⟨hx,hy,hu⟩ := hγ.2.1 t
    exact qMomentImaginary _ _ (actualRoundUnitMomentumDualVelocity F _ _ hx hy hu).1
  obtain ⟨a,ha⟩ := radialGradientCoefficientCommon hk F hF hscalar (v 0) (hvm' 0)
  let ω := imag3 (phiGrad hk F 0)
  let ζ := fun t => Q4.add ω (Q4.scale a (V t))
  have hζ : ∀ t, imag3 (phiGrad hk F (v' t))=ζ t := by
    intro t
    rw [←hv' t,ha (v t) (hvconst' t)]
    have h := imagCoordinatesInverse (V t) (hV t)
    change imag3 (v t)=V t at h
    have he : imag3 (phiGrad hk F 0+a • v t)=
        Q4.add ω (Q4.scale a (imag3 (v t))) := by
      apply Q4.extCoordinates <;> simp [imag3,ω,Q4.add,Q4.scale,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [he,h]
  have hc : ∀ t, phiC hk F (v' t)=c := by
    intro t
    rw [←hv' t]
    exact (phiCEqualRadiusActual hk F hF hscalar (v 0) (v t) (hvm' 0) (hvconst' t)).symm
  have hR : ∀ t, 0<R t := fun t => roundLengthPositive _
    (actualUnitMomentumNonzero F _ _ (hγ.2.1 t).1 (hγ.2.1 t).2.1 (hγ.2.1 t).2.2)
  change ∀ t, R t = R 0 at hRconst
  have hN : N=(fun r => (R 0)⁻¹ • P r) := by
    funext r
    change (R r)⁻¹ • P r=_
    rw [hRconst r]
  refine ⟨a,ω,imag3Imaginary _,hV,?_,?_⟩
  · intro t
    have h := (actualMixedConservedRates hk F hF n hAtlas γ hγ t (hvm t)).2.1
    change HasQDerivAt M (Q4.sub (Q4.mul (M t) (imag3 (phiGrad hk F (v' t))))
      (Q4.mul (imag3 (phiGrad hk F (v' t))) (M t))) t at h
    rw [hζ t] at h
    have hd := qDerivativeConstantRealScale M _ (R 0)⁻¹ t h
    have he : V=(fun r => Q4.scale (R 0)⁻¹ (M r)) := by
      funext r
      change qHerm (fromReal (γ r)) (fromReal (N r))=_
      rw [hN,qHermScaleRealRight]
    have hAlg : Q4.scale (R 0)⁻¹ (Q4.sub (Q4.mul (M t) (ζ t)) (Q4.mul (ζ t) (M t)))=
        Q4.sub (Q4.mul (V t) (ζ t)) (Q4.mul (ζ t) (V t)) := by
      rw [he]
      apply Q4.extCoordinates <;> simp [Q4.mul,Q4.scale,Q4.sub,Q4.add,Q4.neg] <;> ring
    rwa [←he,hAlg] at hd
  · intro t
    obtain ⟨hx,hy,hu⟩ := hγ.2.1 t
    have hY := actualMixedUnitVelocityFormula hk F hF (γ t) (deriv γ t) hx hy hu (hvm t)
    change deriv γ t=(phiC hk F (v' t)/R t) • P t+rightAct (γ t) (imag3 (phiGrad hk F (v' t))) at hY
    rw [hc t,hζ t] at hY
    have hY' : deriv γ t=c • N t+rightAct (γ t) (ζ t) := by
      rw [hY]
      change _=c • ((R t)⁻¹ • P t)+_
      rw [smul_smul,div_eq_mul_inv]
    have hgd := (hγ.1.differentiable (by simp) t).hasDerivAt
    have hP := actualMixedUnitMomentumFormula hk F hF n hAtlas γ hγ t (hvm t)
    change deriv P t=(-phiC hk F (v' t)*R t) • γ t+
      rightAct (P t) (imag3 (phiGrad hk F (v' t))) at hP
    rw [hc t,hζ t] at hP
    have hpd := ((actualPrimalMomentumAlongGeodesic F γ hγ).differentiable (by simp) t).hasDerivAt
    rw [hP] at hpd
    have hnd := hpd.const_smul (R 0)⁻¹
    change N = (R 0)⁻¹ • P at hN
    rw [←hN] at hnd
    change N = fun t => (R 0)⁻¹ • P t at hN
    have hAlg : (R 0)⁻¹ • ((-c*R t) • γ t+rightAct (P t) (ζ t))=
        (-c) • γ t+rightAct (N t) (ζ t) := by
      rw [smul_add,smul_smul,hRconst t,hN,rightActScaleActual]
      have hmul : (R 0)⁻¹*(-c*R 0)= -c := by field_simp [ne_of_gt (hR 0)]
      rw [hmul]
    exact ⟨by rwa [hY'] at hgd,by rwa [hAlg] at hnd⟩

end
end HomogeneousRanders
