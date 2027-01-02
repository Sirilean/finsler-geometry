import HomogeneousRanders.ActualSU2NormalKilling
import HomogeneousRanders.ActualSU2GramDeterminant

/-! A true moving round-orthonormal normal frame is obtained
by actual quaternionic conjugation of the initial body pair.
The original tangent Killing fields are exactly its right-linear
images; these frame vectors are not chosen independently. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem su2ConjugationCross (X : Q4) (hX : Q4.sqNorm X=1)
    (u w : Vec (Fin 3)) :
    su2BodyCross (mixedConjugation X u) (mixedConjugation X w)=
      mixedConjugation X (su2BodyCross u w) := by
  let A := Q4.mul (Q4.mul (Q4.conj X) (imag3 u)) X
  let B := Q4.mul (Q4.mul (Q4.conj X) (imag3 w)) X
  have hXi : Q4.mul X (Q4.conj X)=Q4.one := by
    rw [Q4.mulConj,hX]
    apply Q4.extCoordinates <;> simp [Q4.scale,Q4.one]
  have hu : imag3 (mixedConjugation X u)=A :=
    imagCoordinatesInverse A (mixedConjugationImaginary X u)
  have hw : imag3 (mixedConjugation X w)=B :=
    imagCoordinatesInverse B (mixedConjugationImaginary X w)
  have hC : Q4.cross A B=Q4.mul (Q4.mul (Q4.conj X) (Q4.cross (imag3 u) (imag3 w))) X := by
    have hcomm : Q4.mul A B=Q4.mul (Q4.mul (Q4.conj X) (Q4.mul (imag3 u) (imag3 w))) X := by
      unfold A B
      rw [Q4.mulAssoc (Q4.mul (Q4.conj X) (imag3 u)) ,←Q4.mulAssoc X,
        ←Q4.mulAssoc X (Q4.conj X),hXi,Q4.oneMul,←Q4.mulAssoc,Q4.mulAssoc (Q4.conj X) (imag3 _)]
    have hcomm' : Q4.mul B A=Q4.mul (Q4.mul (Q4.conj X) (Q4.mul (imag3 w) (imag3 u))) X := by
      unfold A B
      rw [Q4.mulAssoc (Q4.mul (Q4.conj X) (imag3 w)) ,←Q4.mulAssoc X,
        ←Q4.mulAssoc X (Q4.conj X),hXi,Q4.oneMul,←Q4.mulAssoc,Q4.mulAssoc (Q4.conj X) (imag3 _)]
    have hc := Q4.commutatorCross A B
    have hu' := Q4.commutatorCross (imag3 u) (imag3 w)
    rw [hcomm,hcomm',←Q4.mulSubLeft,←Q4.mulSubRight,hu'] at hc
    have ht : Q4.mul (Q4.mul (Q4.conj X) (Q4.scale 2 (Q4.cross (imag3 u) (imag3 w)))) X=
      Q4.scale 2 (Q4.mul (Q4.mul (Q4.conj X) (Q4.cross (imag3 u) (imag3 w))) X) := by
      apply Q4.extCoordinates <;> simp [Q4.mul,Q4.scale] <;> ring
    rw [ht] at hc
    apply Q4.extCoordinates
    · have h := congrArg Q4.r hc; simp [Q4.scale] at h; linarith
    · have h := congrArg Q4.i hc; simp [Q4.scale] at h; linarith
    · have h := congrArg Q4.j hc; simp [Q4.scale] at h; linarith
    · have h := congrArg Q4.k hc; simp [Q4.scale] at h; linarith
  have hci : Q4.Imaginary (Q4.cross (imag3 u) (imag3 w)) := rfl
  unfold su2BodyCross
  rw [hu,hw,hC]
  unfold mixedConjugation
  rw [imagCoordinatesInverse _ hci]

theorem su2KillingBodyRepresentation (x : Vec (QIndex 1)) (hx : OnSphere x)
    (u : Vec (Fin 3)) :
    su2BodyRightLinear x (mixedConjugation (getQ1 x) u)=
      qIsotropyField (fromReal (baseX (by decide : 1≤1))) (imag3 u) x := by
  apply (Function.LeftInverse.injective putGetQ1)
  change getQ1 (rightAct x (imag3 (mixedConjugation (getQ1 x) u)))=_
  rw [getQ1RightAction,su2LeftKillingFieldActual]
  let X := getQ1 x
  have hX : Q4.sqNorm X=1 := by rw [getQ1Norm]; exact hx
  have hXi : Q4.mul X (Q4.conj X)=Q4.one := by
    rw [Q4.mulConj,hX]
    apply Q4.extCoordinates <;> simp [Q4.scale,Q4.one]
  change Q4.mul X (imag3 (mixedConjugation X u))=Q4.mul (imag3 u) X
  unfold mixedConjugation
  rw [imagCoordinatesInverse _ (mixedConjugationImaginary X u)]
  rw [←Q4.mulAssoc X,←Q4.mulAssoc X,hXi,Q4.oneMul]

theorem actualSU2BodyNormalConjugation (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (γ : ℝ → Vec (QIndex 1)) (hγ : UnitGeodesic 3 F γ)
    (hγ0 : γ 0=baseX (by decide : 1≤1)) (n : Vec (Fin 3))
    (hN0 : roundUnitMomentum F (γ 0) (deriv γ 0)=su2BodyRightLinear (γ 0) n) :
    ∀ t, roundUnitMomentum F (γ t) (deriv γ t)=
      su2BodyRightLinear (γ t) (mixedConjugation (getQ1 (γ t)) n) := by
  let P := fun t => primalMomentum F (γ t) (deriv γ t)
  let N := fun t => roundUnitMomentum F (γ t) (deriv γ t)
  let R := fun t => roundLength (P t)
  let X := fun t => getQ1 (γ t)
  let S := fun t => Q4.mul (getQ1 (P t)) (Q4.conj (X t))
  have hS : ∀ t, S t=S 0 := actualSU2SpatialMomentumConstant F hF hAtlas γ hγ
  have hR : ∀ t, R t=R 0 := (actualSU2BodyMomentumConservedNorm F hF hAtlas γ hγ).1
  have hSN : ∀ t, Q4.mul (getQ1 (N t)) (Q4.conj (X t))=Q4.scale (R 0)⁻¹ (S t) := by
    intro t
    change Q4.mul (getQ1 ((R t)⁻¹ • P t)) (Q4.conj (X t))=_
    rw [getQ1Scale,hR t]
    apply Q4.extCoordinates <;> simp [S,Q4.mul,Q4.scale] <;> ring
  have hNq0 : getQ1 (N 0)=imag3 n := by
    unfold N
    rw [hN0]
    change getQ1 (rightAct (γ 0) (imag3 n))=_
    rw [getQ1RightAction,hγ0,getQ1Base,Q4.oneMul]
  have hspace : ∀ t, Q4.mul (getQ1 (N t)) (Q4.conj (X t))=imag3 n := by
    intro t
    rw [hSN t,hS t,←hSN 0,hNq0]
    change Q4.mul (imag3 n) (Q4.conj (getQ1 (γ 0)))=imag3 n
    rw [hγ0,getQ1Base]
    have h1 : Q4.conj Q4.one=Q4.one := by apply Q4.extCoordinates <;> simp [Q4.conj,Q4.one]
    rw [h1,Q4.mulOne]
  intro t
  have hXt : Q4.sqNorm (X t)=1 := by rw [getQ1Norm]; exact (hγ.2.1 t).1
  have hXi : Q4.mul (Q4.conj (X t)) (X t)=Q4.one := by
    rw [Q4.conjMulSelf,hXt]
    apply Q4.extCoordinates <;> simp [Q4.scale,Q4.one]
  have he := congrArg (fun a => Q4.mul a (X t)) (hspace t)
  dsimp only at he
  rw [Q4.mulAssoc,hXi,Q4.mulOne] at he
  rw [su2KillingBodyRepresentation (γ t) (hγ.2.1 t).1]
  apply (Function.LeftInverse.injective putGetQ1)
  rw [su2LeftKillingFieldActual]
  exact he

end
end HomogeneousRanders
