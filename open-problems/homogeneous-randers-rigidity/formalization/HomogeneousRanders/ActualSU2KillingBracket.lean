import HomogeneousRanders.ActualKillingWronskianBracket
import HomogeneousRanders.ActualSU2BodyHessian
import HomogeneousRanders.ActualSU2Euler

/-! In rank one the actual left-action Killing field Xξ(x)=ξx
has the paper's right-invariant bracket, namely −2 ξ×η.
The real primal momentum evaluates the actual Wronskian
on this bracket. The sign is kept explicit. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem actualSU2AmbientKillingBracket (x : Vec (QIndex 1)) (u w : Vec (Fin 3)) :
    let e := fromReal (baseX (by decide : 1≤1))
    getQ1 (qIsotropyField e (imag3 w) (qIsotropyField e (imag3 u) x)-
      qIsotropyField e (imag3 u) (qIsotropyField e (imag3 w) x))=
    Q4.mul (Q4.scale (-2) (imag3 (su2BodyCross u w))) (getQ1 x) := by
  dsimp only
  have h1 := su2LeftKillingFieldActual x (imag3 u)
  have h2 := su2LeftKillingFieldActual x (imag3 w)
  have h3 := su2LeftKillingFieldActual
    (qIsotropyField (fromReal (baseX (by decide : 1≤1))) (imag3 u) x) (imag3 w)
  have h4 := su2LeftKillingFieldActual
    (qIsotropyField (fromReal (baseX (by decide : 1≤1))) (imag3 w) x) (imag3 u)
  have he : ∀ x y : Vec (QIndex 1), getQ1 (x-y)=Q4.sub (getQ1 x) (getQ1 y) := by
    intro a b
    apply Q4.extCoordinates <;> simp [getQ1,fromReal,Q4.sub,Q4.add,Q4.neg,Pi.sub_apply,sub_eq_add_neg]
  rw [he,h3,h4,h1,h2]
  apply Q4.extCoordinates <;> simp [Q4.mul,Q4.sub,Q4.add,Q4.neg,Q4.scale,imag3,su2BodyCross,imagCoordinates,Q4.cross] <;> ring

theorem actualSU2AmbientBracketPairing (x p : Vec (QIndex 1))
    (u w : Vec (Fin 3)) :
    let e := fromReal (baseX (by decide : 1≤1))
    dot p (qIsotropyField e (imag3 w) (qIsotropyField e (imag3 u) x)-
      qIsotropyField e (imag3 u) (qIsotropyField e (imag3 w) x))=
    -2*Q4.ip (Q4.mul (getQ1 p) (Q4.conj (getQ1 x))) (imag3 (su2BodyCross u w)) := by
  dsimp only
  rw [getQ1Pairing,actualSU2AmbientKillingBracket]
  simp [Q4.ip,Q4.mul,Q4.conj,Q4.scale]
  ring

end
end HomogeneousRanders
