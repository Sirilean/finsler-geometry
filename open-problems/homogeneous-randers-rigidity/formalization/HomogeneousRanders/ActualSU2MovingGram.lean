import HomogeneousRanders.ActualSU2MovingFrame

/-! Apply the true body normal inverse determinant to the
actual left Killing–Jacobi pair along its common geodesic.
The same constant support and same actual momentum determine
both B and the primal fundamental Gram. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

def su2MovingKilling (u : Vec (Fin 3)) (x : Vec (QIndex 1)) : Vec (QIndex 1) :=
  qIsotropyField (fromReal (baseX (by decide : 1≤1))) (imag3 u) x

def su2KillingGramAlong (F : SphereMetric (QIndex 1))
    (γ : ℝ → Vec (QIndex 1)) (u w : Vec (Fin 3)) (t : ℝ) : ℝ :=
  fibreHessian F.F (γ t) (deriv γ t)
    (su2MovingKilling u (γ t)) (su2MovingKilling w (γ t))

theorem actualSU2MovingFramePairings (x : Vec (QIndex 1)) (hx : OnSphere x)
    (n u w : Vec (Fin 3)) (hn : dot n n=1) (hu : dot u u=1) (hw : dot w w=1)
    (huw : dot u w=0) (hnu : dot n u=0) (hnw : dot n w=0)
    (hor : su2BodyCross u w=n) :
    let N := mixedConjugation (getQ1 x) n
    let U := mixedConjugation (getQ1 x) u
    let W := mixedConjugation (getQ1 x) w
    dot N N=1 ∧ dot U U=1 ∧ dot W W=1 ∧ dot U W=0 ∧
      dot N U=0 ∧ dot N W=0 ∧ su2BodyCross U W=N := by
  have hX : Q4.sqNorm (getQ1 x)=1 := by rw [getQ1Norm]; exact hx
  have hp : ∀ a b, dot (mixedConjugation (getQ1 x) a) (mixedConjugation (getQ1 x) b)=dot a b := by
    intro a b
    rw [mixedConjugationPairing,hX,one_pow,one_mul]
  dsimp only
  simp only [hp,hn,hu,hw,huw,hnu,hnw,su2ConjugationCross _ hX,hor]
  simp

theorem actualSU2MovingSupportConstant (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (γ : ℝ → Vec (QIndex 1)) (hγ : UnitGeodesic 3 F γ)
    (hγ0 : γ 0=baseX (by decide : 1≤1)) (n : Vec (Fin 3))
    (hN0 : roundUnitMomentum F (γ 0) (deriv γ 0)=su2BodyRightLinear (γ 0) n) :
    ∀ t, bodySupport F (mixedConjugation (getQ1 (γ t)) n)=bodySupport F n := by
  let N := fun t => roundUnitMomentum F (γ t) (deriv γ t)
  let P := fun t => primalMomentum F (γ t) (deriv γ t)
  let R := fun t => roundLength (P t)
  have hN := actualSU2BodyNormalConjugation F hF hAtlas γ hγ hγ0 n hN0
  have hR : ∀ t, R t=R 0 := (actualSU2BodyMomentumConservedNorm F hF hAtlas γ hγ).1
  have hS : ∀ t, support F.F (γ t) (N t)=(R t)⁻¹ := by
    intro t
    obtain ⟨hx,hy,hu⟩ := hγ.2.1 t
    have hPL := actualUnitMomentumLegendre F _ _ hx hy hu
    have hp := actualUnitMomentumNonzero F _ _ hx hy hu
    have h := supportHomogeneousPositive F (γ t) (P t) (R t)⁻¹
      (inv_pos.mpr (roundLengthPositive _ hp)) hx hPL.1 hp
    change support F.F (γ t) (N t)=(R t)⁻¹*support F.F (γ t) (P t) at h
    rw [hPL.2.1,mul_one] at h
    exact h
  intro t
  rw [←actualBodyRightSupportIdentity F hF (γ t) (hγ.2.1 t).1]
  change support F.F (γ t) (su2BodyRightLinear (γ t) (mixedConjugation (getQ1 (γ t)) n))=_
  rw [←hN t]
  change support F.F (γ t) (N t)=_
  change N 0 = su2BodyRightLinear (γ 0) n at hN0
  rw [hS t,hR t,←hS 0,hN0]
  exact actualBodyRightSupportIdentity F hF (γ 0) (hγ.2.1 0).1 n

theorem actualSU2MovingGramProduct (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (γ : ℝ → Vec (QIndex 1)) (hγ : UnitGeodesic 3 F γ)
    (hγ0 : γ 0=baseX (by decide : 1≤1)) (n u w : Vec (Fin 3))
    (hn : dot n n=1) (hu : dot u u=1) (hw : dot w w=1)
    (huw : dot u w=0) (hnu : dot n u=0) (hnw : dot n w=0)
    (hor : su2BodyCross u w=n)
    (hN0 : roundUnitMomentum F (γ 0) (deriv γ 0)=su2BodyRightLinear (γ 0) n) :
    ∀ t, let X := getQ1 (γ t)
      let N := mixedConjugation X n
      let U := mixedConjugation X u
      let W := mixedConjugation X w
      let B := su2BodyHessian F N
      let G := fun a b => su2KillingGramAlong F γ a b t
      (bodySupport F n)^2*(B U U*B W W-B U W*B W U)*
        (G u u*G w w-G u w*G w u)=1 := by
  intro t
  obtain ⟨hN,hU,hW,hUW,hNU,hNW,hCross⟩ :=
    actualSU2MovingFramePairings (γ t) (hγ.2.1 t).1 n u w hn hu hw huw hnu hnw hor
  have hNormal := actualSU2BodyNormalConjugation F hF hAtlas γ hγ hγ0 n hN0 t
  have hDual := (actualRoundUnitMomentumDualVelocity F _ _ (hγ.2.1 t).1
    (hγ.2.1 t).2.1 (hγ.2.1 t).2.2).2.2
  rw [hNormal] at hDual
  have h := actualSU2NormalGramDeterminant F hF (γ t) (deriv γ t) (hγ.2.1 t).1
    (mixedConjugation (getQ1 (γ t)) n) (mixedConjugation (getQ1 (γ t)) u)
    (mixedConjugation (getQ1 (γ t)) w) hN hU hW hUW hCross hNU hNW hDual
  dsimp only at h
  rw [actualSU2MovingSupportConstant F hF hAtlas γ hγ hγ0 n hN0 t] at h
  unfold su2BodyGram at h
  simp only [su2KillingBodyRepresentation (γ t) (hγ.2.1 t).1] at h
  exact h

end
end HomogeneousRanders
