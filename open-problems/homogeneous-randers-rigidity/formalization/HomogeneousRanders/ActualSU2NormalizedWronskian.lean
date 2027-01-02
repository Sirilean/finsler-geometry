import HomogeneousRanders.ActualSU2KillingBracket

/-! The actual conserved spatial covector gives the normalized
SU2 bracket evaluation −2/h for every time of the original
geodesic, with the actual initial body normal n=u×w. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff

theorem actualSU2NormalizedBracketMomentum (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (γ : ℝ → Vec (QIndex 1)) (hγ : UnitGeodesic 3 F γ)
    (hγ0 : γ 0=baseX (by decide : 1≤1)) (n u w : Vec (Fin 3))
    (hn : dot n n=1) (hor : su2BodyCross u w=n)
    (hN0 : roundUnitMomentum F (γ 0) (deriv γ 0)=su2BodyRightLinear (γ 0) n) :
    ∀ t, let e := fromReal (baseX (by decide : 1≤1))
      dot (primalMomentum F (γ t) (deriv γ t))
       (qIsotropyField e (imag3 w) (qIsotropyField e (imag3 u) (γ t))-
         qIsotropyField e (imag3 u) (qIsotropyField e (imag3 w) (γ t)))=
       -2/bodySupport F n := by
  let P := fun t => primalMomentum F (γ t) (deriv γ t)
  let R := roundLength (P 0)
  let N := fun t => roundUnitMomentum F (γ t) (deriv γ t)
  let S := fun t => Q4.mul (getQ1 (P t)) (Q4.conj (getQ1 (γ t)))
  have hp0 : P 0≠0 := actualUnitMomentumNonzero F _ _ (hγ.2.1 0).1
    (hγ.2.1 0).2.1 (hγ.2.1 0).2.2
  have hR : 0<R := roundLengthPositive _ hp0
  have hP0 : P 0=R • N 0 := by
    change P 0=R • (R⁻¹ • P 0)
    rw [smul_smul,mul_inv_cancel₀ (ne_of_gt hR),one_smul]
  have hNq : getQ1 (N 0)=imag3 n := by
    unfold N
    rw [hN0]
    change getQ1 (rightAct (γ 0) (imag3 n))=_
    rw [getQ1RightAction,hγ0,getQ1Base,Q4.oneMul]
  have hS0 : S 0=Q4.scale R (imag3 n) := by
    unfold S
    rw [hP0,getQ1Scale,hNq,hγ0,getQ1Base]
    have h1 : Q4.conj Q4.one=Q4.one := by
      apply Q4.extCoordinates <;> simp [Q4.conj,Q4.one]
    rw [h1,Q4.mulOne]
  have hV0 : imagCoordinates (Q4.mul (Q4.conj (getQ1 (γ 0))) (getQ1 (N 0)))=n := by
    rw [hNq,hγ0,getQ1Base]
    have h1 : Q4.conj Q4.one=Q4.one := by
      apply Q4.extCoordinates <;> simp [Q4.conj,Q4.one]
    rw [h1,Q4.oneMul]
    funext i
    fin_cases i <;> simp [imagCoordinates,imag3]
  have hH := (actualSU2BodyMomentumConservedNorm F hF hAtlas γ hγ).2.2 0
  change bodySupport F (imagCoordinates (Q4.mul (Q4.conj (getQ1 (γ 0))) (getQ1 (N 0))))=R⁻¹ at hH
  rw [hV0] at hH
  have hS : ∀ t, S t=S 0 := actualSU2SpatialMomentumConstant F hF hAtlas γ hγ
  dsimp only
  intro t
  rw [actualSU2AmbientBracketPairing,hor]
  change -2*Q4.ip (S t) (imag3 n)= -2/bodySupport F n
  rw [hS t,hS0,hH]
  have hp : Q4.ip (Q4.scale R (imag3 n)) (imag3 n)=R := by
    have hh := imag3Norm n
    rw [hn] at hh
    change Q4.sqNorm (imag3 n)=1 at hh
    simp [Q4.ip,Q4.scale,Q4.sqNorm] at hh ⊢
    nlinarith [congrArg (fun z => R*z) hh]
  rw [hp]
  field_simp [ne_of_gt hR]

end
end HomogeneousRanders
