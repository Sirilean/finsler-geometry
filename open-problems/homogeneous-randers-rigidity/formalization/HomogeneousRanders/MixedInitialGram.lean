import HomogeneousRanders.MixedInitialKilling

/-!
# Actual initial isotropy derivative Gram

The previously derived horizontal velocity coefficient gives
J'_xi(0)=c sqrt(1-r²)e xi. The true mixed normal inverse yields the
initial scalar Gram factor c(1-r²)/H. All fields are evaluated at
the same actual initial covector and primal velocity.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem qIsotropyFieldRealMoment {k : ℕ} (e y : Vec (QIndex k)) (ξ : Q4) (a : ℝ)
    (h : qHerm (fromReal e) (fromReal y)=Q4.realQ a) :
    qIsotropyField (fromReal e) ξ y=a • rightAct e ξ := by
  unfold qIsotropyField
  rw [h]
  funext ij
  rcases ij with ⟨i,j⟩
  fin_cases j <;>
    simp [rightAct,qRight,Q4.realQ,Q4.scale,Q4.one,Q4.mul,toReal] <;> ring

theorem fibreHessianSmulFirst {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x y u w : Vec ι) (a : ℝ) :
    fibreHessian F.F x y (a • u) w=a*fibreHessian F.F x y u w := by
  unfold fibreHessian
  rw [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]

theorem fibreHessianSmulSecond {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x y u w : Vec ι) (a : ℝ) :
    fibreHessian F.F x y u (a • w)=a*fibreHessian F.F x y u w := by
  unfold fibreHessian
  rw [map_smul,smul_eq_mul]

theorem actualMixedInitialKillingGram {k : ℕ}
    (hk : 2≤k) (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (x p e y : Vec (QIndex k)) (v : Q4)
    (hx : OnSphere x) (hp : Tangent x p) (hpp : dot p p=1)
    (hex : qHerm (fromReal x) (fromReal e)=Q4.zero)
    (he : qHerm (fromReal e) (fromReal e)=Q4.one)
    (hy : DualVelocity F x p y)
    (hv : dot (momentCoordinates x p) (momentCoordinates x p)<1)
    (hvq : Q4.sqNorm v<1)
    (hdecomp : p=rightAct x v+Real.sqrt (1-Q4.sqNorm v) • e)
    (ξ η : Q4) (hξ : Q4.Imaginary ξ) (hη : Q4.Imaginary η) :
    let c := phiC hk F (momentCoordinates x p)
    support F.F x p*fibreHessian F.F x y
      (qIsotropyField (fromReal e) ξ y) (qIsotropyField (fromReal e) η y)=
      c*(1-Q4.sqNorm v)*Q4.ip ξ η := by
  let c := phiC hk F (momentCoordinates x p)
  let b := Real.sqrt (1-Q4.sqNorm v)
  have hc : 0<c := actualMixedCPositive hk F hF _ hv
  have hb2 : b^2=1-Q4.sqNorm v := Real.sq_sqrt (sub_nonneg.mpr hvq.le)
  have hm := actualMixedHorizontalVelocity hk F hF x p e y v hx hp hpp he hex hy hv hdecomp
  have hξfield := qIsotropyFieldRealMoment e y ξ (c*b) hm
  have hηfield := qIsotropyFieldRealMoment e y η (c*b) hm
  let Z := rightAct e ξ
  let W := rightAct e η
  have hZ : Tangent x Z := by
    change dot x (rightAct e ξ)=0
    rw [←qHermRealPart,qHermRightActionActual,hex]
    simp [Q4.mul,Q4.zero]
  have hW : Tangent x W := by
    change dot x (rightAct e η)=0
    rw [←qHermRealPart,qHermRightActionActual,hex]
    simp [Q4.mul,Q4.zero]
  have hmp := actualMixedHorizontalMomentum x p e v he hex hdecomp
  have hZp : dot p Z=0 := by
    unfold Z
    rw [←qMomentPairingActual,hmp]
    simp [Q4.realQ,Q4.scale,Q4.one,Q4.ip,show ξ.r=0 from hξ]
  have hWp : dot p W=0 := by
    unfold W
    rw [←qMomentPairingActual,hmp]
    simp [Q4.realQ,Q4.scale,Q4.one,Q4.ip,show η.r=0 from hη]
  have hLZ : momentCoordinates x Z=0 := momentZeroOfPerpLine x e ξ hex
  have hLW : momentCoordinates x W=0 := momentZeroOfPerpLine x e η hex
  have hZW : dot Z W=Q4.ip ξ η := by
    exact qLineGram (fromReal e) ξ η he
  have hB := actualMixedNormalInversePairing hk F hF x p Z W hx hp hpp hZ hZp hW hWp y hy hv
  dsimp only at hB
  rw [hLZ,hLW,matrixActZeroVector,hZW] at hB
  have hB' : support F.F x p*fibreHessian F.F x y Z W=c⁻¹*Q4.ip ξ η := by
    simpa [c,dot] using hB
  rw [hξfield,hηfield,fibreHessianSmulFirst,fibreHessianSmulSecond]
  change support F.F x p*(c*b*(c*b*fibreHessian F.F x y Z W))=
    c*(1-Q4.sqNorm v)*Q4.ip ξ η
  calc
    _=(c*b)^2*(support F.F x p*fibreHessian F.F x y Z W) := by ring
    _=_ := by rw [hB',mul_pow,hb2]; field_simp [ne_of_gt hc]

end
end HomogeneousRanders
