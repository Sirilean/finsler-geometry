import HomogeneousRanders.ActualNormalizedMixedDynamics

/-! Actual mixed geodesic reconstruction in the original
quaternionic coordinates. The covering atlas is supplied by
the paper's flag-curvature hypothesis, not added to its main
statement. The earlier standalone MixedPhaseGoal omitted
that atlas argument, so its unconditional wrapper is not claimed. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem actualMixedPhaseWithAtlas {k : ℕ}
    (hk : 2≤k) (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (hAtlas : HasAtlas (ι:=QIndex k) (4*k-1))
    (hscalar : ∀ v : Vec (Fin 3), dot v v<1 →
      ∃ d : ℝ, mixedD hk F v=d • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (γ : ℝ → Vec (QIndex k)) (x n e y : Vec (QIndex k)) (v : Q4)
    (hγ : UnitGeodesic (4*k-1) F γ)
    (hm : QuaternionicMixedParameters x n e v)
    (hy : DualVelocity F x n y) (hγ0 : γ 0=x) (hγd : deriv γ 0=y) :
    ∃ q : ℝ → Q4, q 0=Q4.one ∧ (∀ t, Q4.sqNorm (q t)=1) ∧
      ∀ t, γ t=rightAct
        (Real.cos (phiC hk F (imagCoordinates v)*t) • x+
         Real.sin (phiC hk F (imagCoordinates v)*t) • n) (q t) := by
  let N := fun r => roundUnitMomentum F (γ r) (deriv γ r)
  let V := fun r => qHerm (fromReal (γ r)) (fromReal (N r))
  let c := phiC hk F (momentCoordinates (γ 0) (N 0))
  have hN0 : N 0=n := by
    unfold N
    rw [hγ0,hγd]
    exact actualRoundMomentumOfDualVelocity F x n y hm.1 hm.2.1 hm.2.2.1 hy
  have hv0 : momentCoordinates (γ 0) (N 0)=imagCoordinates v := by
    unfold momentCoordinates
    rw [hγ0,hN0,←hm.2.2.2.1]
  have hinside : dot (momentCoordinates (γ 0) (N 0)) (momentCoordinates (γ 0) (N 0))<1 := by
    rw [hv0,imagCoordinatesNorm v hm.2.2.2.2.1]
    exact hm.2.2.2.2.2.1
  obtain ⟨a,ω,hω,hV,hVder,hflow⟩ :=
    actualNormalizedMixedDynamics hk F hF hscalar (4*k-1) hAtlas γ hγ hinside
  obtain ⟨q,hq0,hqn,hqd⟩ := actualRadialQuaternionPhase V ω a hω hV hVder
  let ζ := fun t => Q4.add ω (Q4.scale a (V t))
  have hζ : ∀ t, Q4.Imaginary (ζ t) := by
    intro t
    change ω.r+a*(V t).r=0
    rw [hω,hV t,mul_zero,add_zero]
  have hγq : ∀ i t, HasQDerivAt (fun r => fromReal (γ r) i)
      (Q4.add (Q4.scale c (fromReal (N t) i)) (Q4.mul (fromReal (γ t) i) (ζ t))) t := by
    intro i t
    have h := realQuaternionCoordinateDerivative γ _ t (hflow t).1 i
    rw [fromRealAdd,fromRealScale] at h
    unfold qVecAdd qVecScale at h
    rw [show fromReal (rightAct (γ t) (ζ t)) i=Q4.mul (fromReal (γ t) i) (ζ t) by
      unfold rightAct
      rw [quaternionRealRoundTrip]
      ] at h
    exact h
  have hNq : ∀ i t, HasQDerivAt (fun r => fromReal (N r) i)
      (Q4.add (Q4.scale (-c) (fromReal (γ t) i)) (Q4.mul (fromReal (N t) i) (ζ t))) t := by
    intro i t
    have h := realQuaternionCoordinateDerivative N _ t (hflow t).2 i
    rw [fromRealAdd,fromRealScale] at h
    unfold qVecAdd qVecScale at h
    rw [show fromReal (rightAct (N t) (ζ t)) i=Q4.mul (fromReal (N t) i) (ζ t) by
      unfold rightAct
      rw [quaternionRealRoundTrip]
      ] at h
    exact h
  refine ⟨q,hq0,hqn,?_⟩
  intro t
  have hphase : ∀ i : Fin k,
      Q4.mul (fromReal (γ t) i) (Q4.conj (q t))=
        Q4.add (Q4.scale (Real.cos (c*t)) (fromReal x i))
          (Q4.scale (Real.sin (c*t)) (fromReal n i)) := by
    intro i
    let X := fun r => Q4.mul (fromReal (γ r) i) (Q4.conj (q r))
    let Y := fun r => Q4.mul (fromReal (N r) i) (Q4.conj (q r))
    have hXd : ∀ r, HasQDerivAt X (Q4.scale c (Y r)) r := fun r =>
      qPhaseCancellation (fun s => fromReal (γ s) i) (fun s => fromReal (N s) i)
        q ζ c r (hζ r) (hγq i r) (hqd r)
    have hYd : ∀ r, HasQDerivAt Y (Q4.scale (-c) (X r)) r := fun r =>
      qPhaseCancellation (fun s => fromReal (N s) i) (fun s => fromReal (γ s) i)
        q ζ (-c) r (hζ r) (hNq i r) (hqd r)
    have h := quaternionRotationSolution X Y c hXd hYd t
    have hX0 : X 0=fromReal x i := by
      unfold X
      rw [hγ0,hq0]
      apply Q4.extCoordinates <;> simp [Q4.conj,Q4.one,Q4.mul]
    have hY0 : Y 0=fromReal n i := by
      unfold Y
      rw [hN0,hq0]
      apply Q4.extCoordinates <;> simp [Q4.conj,Q4.one,Q4.mul]
    rwa [hX0,hY0] at h
  have hcoord : ∀ i : Fin k,
      fromReal (γ t) i=Q4.mul
        (Q4.add (Q4.scale (Real.cos (c*t)) (fromReal x i))
          (Q4.scale (Real.sin (c*t)) (fromReal n i))) (q t) := by
    intro i
    have h := congrArg (fun z => Q4.mul z (q t)) (hphase i)
    dsimp only at h
    rw [Q4.mulAssoc,Q4.conjMulSelf,hqn t] at h
    have h1 : Q4.scale 1 Q4.one=Q4.one := by
      apply Q4.extCoordinates <;> simp [Q4.scale,Q4.one]
    rwa [h1,Q4.mulOne] at h
  have hc : c=phiC hk F (imagCoordinates v) := by unfold c; rw [hv0]
  rw [←hc]
  apply (Function.LeftInverse.injective (realQuaternionRoundTrip (k:=k)))
  funext i
  unfold rightAct
  rw [quaternionRealRoundTrip,fromRealAdd,fromRealScale,fromRealScale]
  exact hcoord i

theorem actualMixedPhaseFromScalarFlag {k : ℕ}
    (hk : 2≤k) (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (hflag : ScalarFlag (4*k-1) F)
    (γ : ℝ → Vec (QIndex k)) (x n e y : Vec (QIndex k)) (v : Q4)
    (hγ : UnitGeodesic (4*k-1) F γ)
    (hm : QuaternionicMixedParameters x n e v)
    (hy : DualVelocity F x n y) (hγ0 : γ 0=x) (hγd : deriv γ 0=y) :
    ∃ q : ℝ → Q4, q 0=Q4.one ∧ (∀ t, Q4.sqNorm (q t)=1) ∧
      ∀ t, γ t=rightAct
        (Real.cos (phiC hk F (imagCoordinates v)*t) • x+
         Real.sin (phiC hk F (imagCoordinates v)*t) • n) (q t) :=
  actualMixedPhaseWithAtlas hk F hF hflag.1 (actualMixedDScalar k hk F hF hflag)
    γ x n e y v hγ hm hy hγ0 hγd

end
end HomogeneousRanders
