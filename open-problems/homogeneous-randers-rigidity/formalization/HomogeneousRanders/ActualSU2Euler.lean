import HomogeneousRanders.ActualSU2BodyGradient

/-! True Euler equation for the SU2 body unit momentum: its
left-trivialized velocity is the actual support gradient and
its conserved spatial momentum gives the genuine commutator.
Thus the paper's body-sphere Hamiltonian vector field is
obtained from the canonical geodesic, not postulated. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff

def su2BodyCross (u v : Vec (Fin 3)) : Vec (Fin 3) :=
  imagCoordinates (Q4.cross (imag3 u) (imag3 v))

theorem getQ1CurveDerivative (γ : ℝ → Vec (QIndex 1)) (y : Vec (QIndex 1))
    (t : ℝ) (h : HasDerivAt γ y t) :
    HasQDerivAt (fun r => getQ1 (γ r)) (getQ1 y) t :=
  realQuaternionCoordinateDerivative γ y t h 0

theorem getQ1Scale (x : Vec (QIndex 1)) (a : ℝ) :
    getQ1 (a • x)=Q4.scale a (getQ1 x) := by
  unfold getQ1
  rw [fromRealScale]
  rfl

theorem actualSU2BodyEuler (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (γ : ℝ → Vec (QIndex 1)) (hγ : UnitGeodesic 3 F γ) :
    let X := fun t => getQ1 (γ t)
    let N := fun t => roundUnitMomentum F (γ t) (deriv γ t)
    let V := fun t => Q4.mul (Q4.conj (X t)) (getQ1 (N t))
    let v := fun t => imagCoordinates (V t)
    ∀ t, dot (v t) (v t)=1 ∧
      HasDerivAt v ((2:ℝ) • su2BodyCross (v t) (su2BodySphericalGrad F (v t))) t := by
  let X := fun t => getQ1 (γ t)
  let P := fun t => primalMomentum F (γ t) (deriv γ t)
  let R := fun t => roundLength (P t)
  let N := fun t => roundUnitMomentum F (γ t) (deriv γ t)
  let V := fun t => Q4.mul (Q4.conj (X t)) (getQ1 (N t))
  let v := fun t => imagCoordinates (V t)
  let Y := fun t => Q4.mul (Q4.conj (X t)) (getQ1 (deriv γ t))
  let S := fun t => Q4.mul (getQ1 (P t)) (Q4.conj (X t))
  let S0 := Q4.scale (R 0)⁻¹ (S 0)
  have hSn := actualSU2SpatialMomentumConstant F hF hAtlas γ hγ
  obtain ⟨hR,hV,hH⟩ := actualSU2BodyMomentumConservedNorm F hF hAtlas γ hγ
  change ∀ t, R t=R 0 at hR
  change ∀ t, S t=S 0 at hSn
  change ∀ t, Q4.Imaginary (V t) ∧ Q4.sqNorm (V t)=1 at hV
  have hX : ∀ t, Q4.sqNorm (X t)=1 := by
    intro t
    change Q4.sqNorm (getQ1 (γ t))=1
    rw [getQ1Norm]
    exact (hγ.2.1 t).1
  have hXinv : ∀ t, Q4.mul (X t) (Q4.conj (X t))=Q4.one ∧
      Q4.mul (Q4.conj (X t)) (X t)=Q4.one := by
    intro t
    rw [Q4.mulConj,Q4.conjMulSelf,hX t]
    constructor <;> (apply Q4.extCoordinates <;> simp [Q4.scale,Q4.one])
  have hspace : ∀ t, Q4.mul (getQ1 (N t)) (Q4.conj (X t))=S0 := by
    intro t
    change Q4.mul (getQ1 ((R t)⁻¹ • P t)) (Q4.conj (X t))=S0
    rw [getQ1Scale,hR t]
    have hh : Q4.mul (Q4.scale (R 0)⁻¹ (getQ1 (P t))) (Q4.conj (X t))=
        Q4.scale (R 0)⁻¹ (S t) := by
      apply Q4.extCoordinates <;> simp [S,Q4.mul,Q4.scale,Q4.conj] <;> ring
    rw [hh,hSn t]
  have hVrep : V=(fun r => Q4.mul (Q4.mul (Q4.conj (X r)) S0) (X r)) := by
    funext r
    rw [←hspace r]
    unfold V
    rw [Q4.mulAssoc (Q4.conj (X r)),
      Q4.mulAssoc (getQ1 (N r)),(hXinv r).2,Q4.mulOne]
  have hY : ∀ t, Q4.Imaginary (Y t) ∧
      imag3 (su2BodyGrad F (v t))=Y t := by
    intro t
    obtain ⟨hx,hy,hu⟩ := hγ.2.1 t
    have h := actualSU2BodyVelocityGradient F hF (γ t) (deriv γ t) hx hy hu
    exact ⟨h.2.2.1,h.2.2.2.1⟩
  have hXd : ∀ t, HasQDerivAt X (Q4.mul (X t) (Y t)) t := by
    intro t
    have h := getQ1CurveDerivative γ (deriv γ t) t
      ((hγ.1.differentiable (by simp) t).hasDerivAt)
    have he : Q4.mul (X t) (Y t)=getQ1 (deriv γ t) := by
      unfold Y
      rw [←Q4.mulAssoc,(hXinv t).1,Q4.oneMul]
    rwa [he]
  dsimp only
  intro t
  have hv1 : dot (v t) (v t)=1 := by
    change dot (imagCoordinates (V t)) (imagCoordinates (V t))=1
    rw [imagCoordinatesNorm _ (hV t).1,(hV t).2]
  refine ⟨hv1,?_⟩
  have hconj := qConjugatePhaseDerivative X Y t (hY t).1 (hXd t)
  have hconst : HasQDerivAt (fun _ => S0) Q4.zero t :=
    ⟨hasDerivAt_const t S0.r,hasDerivAt_const t S0.i,hasDerivAt_const t S0.j,hasDerivAt_const t S0.k⟩
  have hd1 := qDerivativeMul (fun r => Q4.conj (X r)) (fun _ => S0) _ _ t hconj hconst
  have hd2 := qDerivativeMul (fun r => Q4.mul (Q4.conj (X r)) S0) X _ _ t hd1 (hXd t)
  have hAlg : Q4.add
      (Q4.mul (Q4.add (Q4.mul (Q4.neg (Q4.mul (Y t) (Q4.conj (X t)))) S0)
        (Q4.mul (Q4.conj (X t)) Q4.zero)) (X t))
      (Q4.mul (Q4.mul (Q4.conj (X t)) S0) (Q4.mul (X t) (Y t)))=
      Q4.sub (Q4.mul (V t) (Y t)) (Q4.mul (Y t) (V t)) := by
    rw [hVrep]
    apply Q4.extCoordinates <;> simp [Q4.mul,Q4.add,Q4.sub,Q4.neg,Q4.zero,Q4.conj] <;> ring
  rw [←hVrep,hAlg] at hd2
  rw [Q4.commutatorCross (V t) (Y t)] at hd2
  have hvRep : imag3 (v t)=V t := imagCoordinatesInverse _ (hV t).1
  have hyRep := (hY t).2
  have hCross : Q4.cross (V t) (Y t)=
      Q4.cross (imag3 (v t)) (imag3 (su2BodySphericalGrad F (v t))) := by
    rw [←hvRep,←hyRep]
    unfold su2BodySphericalGrad
    apply Q4.extCoordinates <;> simp [Q4.cross,imag3,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring
  rw [hCross] at hd2
  apply hasDerivAt_pi.2
  intro i
  fin_cases i
  · exact hd2.2.1
  · exact hd2.2.2.1
  · exact hd2.2.2.2

end
end HomogeneousRanders
