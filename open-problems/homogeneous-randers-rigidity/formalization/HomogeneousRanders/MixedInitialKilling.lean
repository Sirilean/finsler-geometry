import HomogeneousRanders.RadialSupportProof

/-!
# Initial mixed isotropy fields and their actual Gram

The horizontal component of the true Legendre velocity is computed
from the original support derivative, not imposed as a velocity
initial condition. The derivative of the linear Killing field is
then the explicit e xi times the actual horizontal coefficient.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators

theorem momentZeroOfPerpLine {k : ℕ} (x e : Vec (QIndex k)) (ζ : Q4)
    (he : qHerm (fromReal x) (fromReal e)=Q4.zero) :
    momentCoordinates x (rightAct e ζ)=0 := by
  unfold momentCoordinates
  rw [qHermRightActionActual,he]
  funext i
  fin_cases i <;> simp [Q4.mul,Q4.zero,imagCoordinates]

theorem actualHorizontalVelocityPairing {k : ℕ}
    (hk : 2≤k) (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (x p e y : Vec (QIndex k)) (hx : OnSphere x) (hp : Tangent x p)
    (hpp : dot p p=1) (he : qHerm (fromReal x) (fromReal e)=Q4.zero)
    (hy : DualVelocity F x p y)
    (hv : dot (momentCoordinates x p) (momentCoordinates x p)<1) (ζ : Q4) :
    dot y (rightAct e ζ)=phiC hk F (momentCoordinates x p)*dot p (rightAct e ζ) := by
  have hpn : p≠0 := by intro heq; rw [heq] at hpp; simp [dot] at hpp
  have hW : Tangent x (rightAct e ζ) := by
    change dot x (rightAct e ζ)=0
    rw [←qHermRealPart,qHermRightActionActual,he]
    simp [Q4.mul,Q4.zero]
  have hR : roundLength p=1 := by rw [roundLength,hpp,Real.sqrt_one]
  have hinside : dot ((roundLength p)⁻¹ • momentCoordinates x p)
      ((roundLength p)⁻¹ • momentCoordinates x p)<1 := by simpa [hR] using hv
  have h := actualMixedSupportFirstDerivative hk F hF x p (rightAct e ζ) hx hp hW hpn hinside
  dsimp only at h
  rw [hy.2.2 _ hW,hR,inv_one,one_smul,one_mul,momentZeroOfPerpLine x e ζ he,map_zero,add_zero] at h
  exact h

theorem qPairingExtensional (a b : Q4)
    (h : ∀ ζ, Q4.ip a ζ=Q4.ip b ζ) : a=b := by
  apply Q4.extCoordinates
  · simpa [Q4.ip,Q4.one] using h Q4.one
  · simpa [Q4.ip,quaternionI] using h quaternionI
  · simpa [Q4.ip] using h ⟨0,0,1,0⟩
  · simpa [Q4.ip] using h ⟨0,0,0,1⟩

theorem actualHorizontalVelocityMoment {k : ℕ}
    (hk : 2≤k) (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (x p e y : Vec (QIndex k)) (hx : OnSphere x) (hp : Tangent x p)
    (hpp : dot p p=1) (he : qHerm (fromReal x) (fromReal e)=Q4.zero)
    (hy : DualVelocity F x p y)
    (hv : dot (momentCoordinates x p) (momentCoordinates x p)<1) :
    qHerm (fromReal e) (fromReal y)=
      Q4.scale (phiC hk F (momentCoordinates x p)) (qHerm (fromReal e) (fromReal p)) := by
  apply qPairingExtensional
  intro ζ
  rw [qMomentPairingActual]
  have h := actualHorizontalVelocityPairing hk F hF x p e y hx hp hpp he hy hv ζ
  rw [h,←qMomentPairingActual]
  simp [Q4.scale,Q4.ip]
  ring

theorem actualMixedHorizontalMomentum {k : ℕ} (x p e : Vec (QIndex k)) (v : Q4)
    (he : qHerm (fromReal e) (fromReal e)=Q4.one)
    (hex : qHerm (fromReal x) (fromReal e)=Q4.zero)
    (hp : p=rightAct x v+Real.sqrt (1-Q4.sqNorm v) • e) :
    qHerm (fromReal e) (fromReal p)=Q4.realQ (Real.sqrt (1-Q4.sqNorm v)) := by
  have hex' : qHerm (fromReal e) (fromReal x)=Q4.zero := by
    rw [←qHermConj,hex,Q4.conjZero]
  rw [hp,qHermAddRealRight,qHermRightActionActual,hex',qHermScaleRealRight,he]
  simp [Q4.zeroMul,Q4.zeroAdd,Q4.realQ]

theorem actualMixedHorizontalVelocity {k : ℕ}
    (hk : 2≤k) (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (x p e y : Vec (QIndex k)) (v : Q4) (hx : OnSphere x) (hp : Tangent x p)
    (hpp : dot p p=1) (he : qHerm (fromReal e) (fromReal e)=Q4.one)
    (hex : qHerm (fromReal x) (fromReal e)=Q4.zero)
    (hy : DualVelocity F x p y)
    (hv : dot (momentCoordinates x p) (momentCoordinates x p)<1)
    (hdecomp : p=rightAct x v+Real.sqrt (1-Q4.sqNorm v) • e) :
    qHerm (fromReal e) (fromReal y)=
      Q4.realQ (phiC hk F (momentCoordinates x p)*Real.sqrt (1-Q4.sqNorm v)) := by
  rw [actualHorizontalVelocityMoment hk F hF x p e y hx hp hpp hex hy hv,
    actualMixedHorizontalMomentum x p e v he hex hdecomp]
  apply Q4.extCoordinates <;> simp [Q4.realQ,Q4.scale,Q4.one]

def qIsotropyMatrix {k : ℕ} (e : QVec k) (ξ : Q4) : QMat k :=
  fun i j => Q4.mul (Q4.mul (e i) ξ) (Q4.conj (e j))

theorem qIsotropyMatrixAction {k : ℕ} (e : QVec k) (ξ : Q4) (z : Vec (QIndex k)) :
    spAct (qIsotropyMatrix e ξ) z=qIsotropyField e ξ z := by
  unfold spAct qIsotropyField
  congr 1
  funext i
  change qSum (fun j => Q4.mul (Q4.mul (Q4.mul (e i) ξ) (Q4.conj (e j))) (fromReal z j))=
    Q4.mul (e i) (Q4.mul ξ (qHerm e (fromReal z)))
  simp only [Q4.mulAssoc]
  rw [qSumMulLeft,qSumMulLeft]
  rfl

theorem actualIsotropyFieldDerivative {k : ℕ}
    (e : QVec k) (ξ : Q4) (γ : ℝ → Vec (QIndex k)) (y : Vec (QIndex k))
    (hγ : HasDerivAt γ y 0) :
    HasDerivAt (fun t => qIsotropyField e ξ (γ t)) (qIsotropyField e ξ y) 0 := by
  let A := (spLinear (qIsotropyMatrix e ξ)).toContinuousLinearMap
  have hd := A.hasFDerivAt.comp_hasDerivAt 0 hγ
  have he : (fun t => A (γ t))=(fun t => qIsotropyField e ξ (γ t)) :=
    funext (fun t => qIsotropyMatrixAction e ξ (γ t))
  change HasDerivAt (fun t => A (γ t)) (A y) 0 at hd
  rw [he,show A y=qIsotropyField e ξ y from qIsotropyMatrixAction e ξ y] at hd
  exact hd

end
end HomogeneousRanders
