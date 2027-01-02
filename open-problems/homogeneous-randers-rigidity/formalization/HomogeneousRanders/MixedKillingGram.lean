import HomogeneousRanders.QuaternionicKillingFlow

/-!
# Actual three-field Gram identity

The fields are the already constructed Killing generators.
Their round Gram and moment coordinates are computed exactly at the
same geodesic position. Once normality is established by Noether,
the actual normal inverse formula yields the paper's Gram equation.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators

def qIsotropyField {k : ℕ} (e : QVec k) (ξ : Q4) (z : Vec (QIndex k)) :
    Vec (QIndex k) := toReal (qRight e (Q4.mul ξ (qHerm e (fromReal z))))

theorem qLineGram {k : ℕ} (e : QVec k) (a b : Q4)
    (he : qHerm e e=Q4.one) :
    dot (toReal (qRight e a)) (toReal (qRight e b))=Q4.ip a b := by
  rw [realHermitianDot,qHermRightScalar,qHermLeftScalar,he,Q4.mulOne]
  simp [Q4.mul,Q4.conj,Q4.ip]

theorem qIsotropyRoundGram {k : ℕ} (e : QVec k) (he : qHerm e e=Q4.one)
    (z : Vec (QIndex k)) (ξ η : Q4) :
    dot (qIsotropyField e ξ z) (qIsotropyField e η z)=
      Q4.sqNorm (qHerm e (fromReal z))*Q4.ip ξ η := by
  unfold qIsotropyField
  rw [qLineGram e _ _ he,Q4.rightMulInner]

theorem qIsotropyMoment {k : ℕ} (e : QVec k) (z : Vec (QIndex k)) (ξ : Q4) :
    qHerm (fromReal z) (fromReal (qIsotropyField e ξ z))=
      Q4.mul (Q4.mul (Q4.conj (qHerm e (fromReal z))) ξ) (qHerm e (fromReal z)) := by
  unfold qIsotropyField
  rw [quaternionRealRoundTrip,qHermRightScalar,←qHermConj e (fromReal z),Q4.mulAssoc]

theorem qIsotropyVanishing {k : ℕ} (e : QVec k) (z : Vec (QIndex k)) (ξ : Q4)
    (hz : qHerm e (fromReal z)=Q4.zero) :
    qIsotropyField e ξ z=0 := by
  unfold qIsotropyField
  rw [hz,Q4.mulZero]
  funext ij
  rcases ij with ⟨i,j⟩
  fin_cases j <;> simp [qRight,Q4.zero,Q4.mul,toReal]

/-- True moment coordinates of the isotropy field in equation (4.6). -/
theorem qIsotropyMomentCoordinates {k : ℕ} (e : QVec k) (z : Vec (QIndex k)) (ξ : Q4) :
    momentCoordinates z (qIsotropyField e ξ z)=
      imagCoordinates (Q4.mul (Q4.mul (Q4.conj (qHerm e (fromReal z))) ξ) (qHerm e (fromReal z))) := by
  unfold momentCoordinates
  rw [qIsotropyMoment]

/-- The exact Gram identity in equation (4.7) at the chosen mixed
state, for the actual two normal Killing fields. Their normality
remains a separate consequence of momentum conservation along the
actual geodesic; it is not assumed in the final theorem. -/
theorem actualMixedKillingGram {k : ℕ}
    (hk : 2≤k) (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (e : QVec k) (he : qHerm e e=Q4.one)
    (z p y : Vec (QIndex k)) (hz : OnSphere z) (hp : Tangent z p)
    (hpp : dot p p=1) (hy : DualVelocity F z p y)
    (ξ η : Q4)
    (hξt : Tangent z (qIsotropyField e ξ z))
    (hηt : Tangent z (qIsotropyField e η z))
    (hξn : dot p (qIsotropyField e ξ z)=0)
    (hηn : dot p (qIsotropyField e η z)=0)
    (hv : dot (momentCoordinates z p) (momentCoordinates z p)<1) :
    let v := momentCoordinates z p
    let b := qHerm e (fromReal z)
    let u := imagCoordinates (Q4.mul (Q4.mul (Q4.conj b) ξ) b)
    let w := imagCoordinates (Q4.mul (Q4.mul (Q4.conj b) η) b)
    support F.F z p*fibreHessian F.F z y (qIsotropyField e ξ z) (qIsotropyField e η z) =
      (phiC hk F v)⁻¹*Q4.sqNorm b*Q4.ip ξ η+
      dot (matrixAct (mixedD hk F v) u) w := by
  have h := actualMixedNormalInversePairing hk F hF z p
    (qIsotropyField e ξ z) (qIsotropyField e η z) hz hp hpp hξt hξn hηt hηn y hy hv
  rw [qIsotropyRoundGram e he z ξ η,qIsotropyMomentCoordinates,qIsotropyMomentCoordinates] at h
  convert h using 1; ring

end
end HomogeneousRanders
