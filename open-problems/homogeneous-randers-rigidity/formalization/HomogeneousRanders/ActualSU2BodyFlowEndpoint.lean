import HomogeneousRanders.ActualSU2BodyFlow

/-! The true SU2 body flow is exactly the original conserved
spatial-momentum conjugation along its actual geodesic. The
actual common endpoint therefore gives its time-π map as
the concrete quaternionic rotation. The stationary critical
directions cannot be reached by noncritical trajectories. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem actualSU2BodyFlowRepresentation (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3) (n : SU2BodySphere)
    (γ : ℝ → Vec (QIndex 1)) (hγ : UnitGeodesic 3 F γ)
    (hγ0 : γ 0=baseX (by decide : 1≤1))
    (hN0 : roundUnitMomentum F (γ 0) (deriv γ 0)=su2BodyRightLinear (γ 0) n.val) :
    ∀ t, (actualSU2BodyFlow F hF hAtlas t n).val=mixedConjugation (getQ1 (γ t)) n.val := by
  let v := fun t => imagCoordinates (Q4.mul (Q4.conj (getQ1 (γ t)))
    (getQ1 (roundUnitMomentum F (γ t) (deriv γ t))))
  let w := actualSU2BodyOrbit F hF hAtlas n
  have hN := actualSU2BodyNormalConjugation F hF hAtlas γ hγ hγ0 n.val hN0
  have hrep : ∀ t, v t=mixedConjugation (getQ1 (γ t)) n.val := by
    intro t
    let X := getQ1 (γ t)
    have hX : Q4.sqNorm X=1 := by rw [getQ1Norm];exact (hγ.2.1 t).1
    have hXi : Q4.mul (Q4.conj X) X=Q4.one := by
      rw [Q4.conjMulSelf,hX]
      apply Q4.extCoordinates <;> simp [Q4.scale,Q4.one]
    unfold v
    rw [hN t]
    change imagCoordinates (Q4.mul (Q4.conj X)
      (getQ1 (rightAct (γ t) (imag3 (mixedConjugation X n.val)))))=_
    rw [getQ1RightAction,←Q4.mulAssoc,hXi,Q4.oneMul]
    funext i
    fin_cases i <;> simp [imagCoordinates,imag3,X]
  have hv0 : v 0=n.val := by
    rw [hrep 0,hγ0,getQ1Base]
    unfold mixedConjugation
    have h1 : Q4.conj Q4.one=Q4.one := by apply Q4.extCoordinates <;> simp [Q4.conj,Q4.one]
    rw [h1,Q4.oneMul,Q4.mulOne]
    funext i
    fin_cases i <;> simp [imagCoordinates,imag3]
  have hv := actualSU2BodyEuler F hF hAtlas γ hγ
  have hw := actualSU2BodyOrbitSpec F hF hAtlas n
  have he := actualSU2BodyOrbitUnique F w v (hw.1.trans hv0.symm) hw.2.1
    (fun t => (hv t).1) hw.2.2.1 (fun t => (hv t).2)
  intro t
  exact (he t).trans (hrep t)

theorem actualSU2BodyFlowCommonEndpoint (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (a : Vec (QIndex 1))
    (hEnd : ∀ γ, UnitGeodesic 3 F γ → γ 0=baseX (by decide : 1≤1) → γ Real.pi=a) :
    ∀ n : SU2BodySphere, (actualSU2BodyFlow F hF hAtlas Real.pi n).val=
      mixedConjugation (getQ1 a) n.val := by
  intro n
  obtain ⟨γ,hγ,hγ0,hN0⟩ := actualSU2InitialBodyGeodesic F hAtlas n
  rw [actualSU2BodyFlowRepresentation F hF hAtlas n γ hγ hγ0 hN0,
    hEnd γ hγ hγ0]

theorem actualSU2BodyFlowAvoidFixed (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (p n : SU2BodySphere) (hcrit : su2BodySphericalGrad F p.val=0) (hne : n≠p) :
    ∀ t, actualSU2BodyFlow F hF hAtlas t n≠p := by
  intro t h
  apply hne
  have h' := congrArg (actualSU2BodyFlow F hF hAtlas (-t)) h
  rw [←actualSU2BodyFlowAdd F hF hAtlas t (-t) n,add_neg_cancel,
    actualSU2BodyFlowZero,actualSU2BodyFlowCriticalFixed F hF hAtlas p hcrit] at h'
  exact h'

end
end HomogeneousRanders
