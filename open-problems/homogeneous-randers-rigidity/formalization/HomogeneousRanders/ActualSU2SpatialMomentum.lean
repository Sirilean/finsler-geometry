import HomogeneousRanders.ActualSU2Coordinates

/-! Genuine spatial and body momentum on Sp(1)=S³. The left
Noether quantities imply the entire imaginary spatial momentum
is constant, and hence the body support value is constant. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem actualSU2SpatialMomentumConstant (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (γ : ℝ → Vec (QIndex 1)) (hγ : UnitGeodesic 3 F γ) :
    let X := fun t => getQ1 (γ t)
    let P := fun t => primalMomentum F (γ t) (deriv γ t)
    let S := fun t => Q4.mul (getQ1 (P t)) (Q4.conj (X t))
    ∀ t, S t=S 0 := by
  let e := fromReal (baseX (by decide : 1≤1))
  let X := fun t => getQ1 (γ t)
  let P := fun t => primalMomentum F (γ t) (deriv γ t)
  let S := fun t => Q4.mul (getQ1 (P t)) (Q4.conj (X t))
  have he : qHerm e e=Q4.one := qHermUnitFromSphere _ (quaternionicBaseXUnit _)
  have hSi : ∀ t, Q4.Imaginary (S t) := by
    intro t
    obtain ⟨hx,hy,hu⟩ := hγ.2.1 t
    have hp : Tangent (γ t) (P t) := (actualUnitMomentumLegendre F _ _ hx hy hu).1
    change (Q4.mul (getQ1 (P t)) (Q4.conj (getQ1 (γ t)))).r=0
    have hh : Q4.ip (getQ1 (P t)) (getQ1 (γ t))=0 := by
      rw [←getQ1Pairing,dotSwapActual]
      exact hp
    simpa [Q4.mul,Q4.conj,Q4.ip] using hh
  have hconstant : ∀ ξ, Q4.Imaginary ξ → Q4.sqNorm ξ=1 → ∀ t,
      Q4.ip (S t) ξ=Q4.ip (S 0) ξ := by
    intro ξ hξ hξ1 t
    have h := actualQuaternionicKillingMomentumConstant F hF 3 hAtlas e he ξ hξ hξ1 γ hγ t
    have hpair : ∀ r, fderiv ℝ (energy F.F (γ r)) (deriv γ r)
        (qIsotropyField e ξ (γ r))=Q4.ip (S r) ξ := by
      intro r
      rw [←primalMomentumPairing F (γ r) (deriv γ r) _
        (hγ.2.1 r).1 (qIsotropyFieldTangent e ξ hξ (γ r))]
      exact su2LeftKillingSpatialMomentumPairing (γ r) (P r) ξ
    rwa [hpair t,hpair 0] at h
  dsimp only
  intro t
  let i : Q4 := ⟨0,1,0,0⟩
  let j : Q4 := ⟨0,0,1,0⟩
  let k : Q4 := ⟨0,0,0,1⟩
  apply Q4.extCoordinates
  · exact (hSi t).trans (hSi 0).symm
  · simpa [Q4.ip,i] using hconstant i (by rfl) (by norm_num [Q4.sqNorm,Q4.ip,i]) t
  · simpa [Q4.ip,j] using hconstant j (by rfl) (by norm_num [Q4.sqNorm,Q4.ip,j]) t
  · simpa [Q4.ip,k] using hconstant k (by rfl) (by norm_num [Q4.sqNorm,Q4.ip,k]) t

theorem actualSU2BodyMomentumConservedNorm (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (γ : ℝ → Vec (QIndex 1)) (hγ : UnitGeodesic 3 F γ) :
    let X := fun t => getQ1 (γ t)
    let P := fun t => primalMomentum F (γ t) (deriv γ t)
    let R := fun t => roundLength (P t)
    let N := fun t => roundUnitMomentum F (γ t) (deriv γ t)
    let V := fun t => Q4.mul (Q4.conj (X t)) (getQ1 (N t))
    (∀ t, R t=R 0) ∧
    (∀ t, Q4.Imaginary (V t) ∧ Q4.sqNorm (V t)=1) ∧
    (∀ t, bodySupport F (imagCoordinates (V t))=(R 0)⁻¹) := by
  let X := fun t => getQ1 (γ t)
  let P := fun t => primalMomentum F (γ t) (deriv γ t)
  let R := fun t => roundLength (P t)
  let N := fun t => roundUnitMomentum F (γ t) (deriv γ t)
  let V := fun t => Q4.mul (Q4.conj (X t)) (getQ1 (N t))
  let S := fun t => Q4.mul (getQ1 (P t)) (Q4.conj (X t))
  have hX : ∀ t, Q4.sqNorm (X t)=1 := by
    intro t
    change Q4.sqNorm (getQ1 (γ t))=1
    rw [getQ1Norm]
    exact (hγ.2.1 t).1
  have hS : ∀ t, S t=S 0 := actualSU2SpatialMomentumConstant F hF hAtlas γ hγ
  have hSn : ∀ t, Q4.sqNorm (S t)=dot (P t) (P t) := by
    intro t
    unfold S
    rw [Q4.sqNormMul,Q4.sqNormConj,hX t,mul_one,getQ1Norm]
  have hR : ∀ t, R t=R 0 := by
    intro t
    unfold R roundLength
    rw [←hSn t,hS t,hSn 0]
  refine ⟨hR,?_,?_⟩
  · intro t
    obtain ⟨hx,hy,hu⟩ := hγ.2.1 t
    obtain ⟨hn,hn1,_⟩ := actualRoundUnitMomentumDualVelocity F _ _ hx hy hu
    constructor
    · change (Q4.mul (Q4.conj (getQ1 (γ t))) (getQ1 (N t))).r=0
      have hh : Q4.ip (getQ1 (γ t)) (getQ1 (N t))=0 := by rw [←getQ1Pairing]; exact hn
      simpa [Q4.mul,Q4.conj,Q4.ip] using hh
    · change Q4.sqNorm (Q4.mul (Q4.conj (X t)) (getQ1 (N t))) = 1
      rw [Q4.sqNormMul,Q4.sqNormConj,hX t,one_mul,getQ1Norm]
      exact hn1
  · intro t
    obtain ⟨hx,hy,hu⟩ := hγ.2.1 t
    have hp := actualUnitMomentumLegendre F _ _ hx hy hu
    obtain ⟨hn,_,_⟩ := actualRoundUnitMomentumDualVelocity F _ _ hx hy hu
    have hpne : P t≠0 := actualUnitMomentumNonzero F _ _ hx hy hu
    have hs := su2BodySupportActual F hF (γ t) (N t) hx hn
    change support F.F (γ t) (N t)=bodySupport F (imagCoordinates (V t)) at hs
    have hh := supportHomogeneousPositive F (γ t) (P t) (R t)⁻¹
      (inv_pos.mpr (roundLengthPositive _ hpne)) hx hp.1 hpne
    change support F.F (γ t) (N t)=(R t)⁻¹*support F.F (γ t) (P t) at hh
    have hpt : support F.F (γ t) (P t)=1 := hp.2.1
    rw [hpt,mul_one,hR t,hs] at hh
    exact hh

end
end HomogeneousRanders
