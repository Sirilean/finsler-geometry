import HomogeneousRanders.ActualSU2BodyHessian
import HomogeneousRanders.SU2OrientedBasis
import HomogeneousRanders.RestrictedDualInverseProof

/-! Exact 2×2 inverse Gram determinant from the real restricted
dual inverse. Body vectors are the original left-trivialized
tangent vectors; the entire normal inverse is used, not an
arbitrary chosen inverse. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem su2RightLinearSurjectiveTangent (x W : Vec (QIndex 1))
    (hx : OnSphere x) (hW : Tangent x W) :
    ∃ w : Vec (Fin 3), su2BodyRightLinear x w=W := by
  let X := getQ1 x
  let V := Q4.mul (Q4.conj X) (getQ1 W)
  have hi : Q4.Imaginary V := by
    change (Q4.mul (Q4.conj (getQ1 x)) (getQ1 W)).r=0
    have h : Q4.ip (getQ1 x) (getQ1 W)=0 := by rw [←getQ1Pairing]; exact hW
    simpa [Q4.mul,Q4.conj,Q4.ip] using h
  have hX : Q4.sqNorm X=1 := by rw [getQ1Norm]; exact hx
  have hXinv : Q4.mul X (Q4.conj X)=Q4.one := by
    rw [Q4.mulConj,hX]
    apply Q4.extCoordinates <;> simp [Q4.scale,Q4.one]
  refine ⟨imagCoordinates V,?_⟩
  apply (Function.LeftInverse.injective putGetQ1)
  change getQ1 (rightAct x (imag3 (imagCoordinates V)))=getQ1 W
  rw [getQ1RightAction,imagCoordinatesInverse V hi]
  change Q4.mul X V=getQ1 W
  unfold V
  rw [←Q4.mulAssoc,hXinv,Q4.oneMul]

theorem su2GramDetAlgebra (h b11 b12 b21 b22 g11 g12 g21 g22 : ℝ)
    (h11 : h*(b11*g11+b12*g12)=1) (h21 : h*(b21*g11+b22*g12)=0)
    (h12 : h*(b11*g21+b12*g22)=0) (h22 : h*(b21*g21+b22*g22)=1) :
    h^2*(b11*b22-b12*b21)*(g11*g22-g12*g21)=1 := by
  calc
    _ = (h*(b11*g11+b12*g12))*(h*(b21*g21+b22*g22))-
      (h*(b11*g21+b12*g22))*(h*(b21*g11+b22*g12)) := by ring
    _ = 1 := by rw [h11,h21,h12,h22]; ring

def su2BodyGram (F : SphereMetric (QIndex 1)) (x y : Vec (QIndex 1))
    (v w : Vec (Fin 3)) : ℝ :=
  fibreHessian F.F x y (su2BodyRightLinear x v) (su2BodyRightLinear x w)

theorem su2BodyNormalInverseRow (F : SphereMetric (QIndex 1)) (hF : SpInvariant F)
    (x y : Vec (QIndex 1)) (hx : OnSphere x)
    (n e f u : Vec (Fin 3))
    (hn : dot n n=1) (he : dot e e=1) (hf : dot f f=1)
    (hef : dot e f=0) (hor : su2BodyCross e f=n)
    (hne : dot n e=0) (hnf : dot n f=0) (hnu : dot n u=0)
    (hy : DualVelocity F x (su2BodyRightLinear x n) y) :
    bodySupport F n*(su2BodyHessian F n e e*su2BodyGram F x y u e+
      su2BodyHessian F n f e*su2BodyGram F x y u f)=dot u e ∧
    bodySupport F n*(su2BodyHessian F n e f*su2BodyGram F x y u e+
      su2BodyHessian F n f f*su2BodyGram F x y u f)=dot u f := by
  let A := su2BodyRightLinear x
  let H := bodySupport F n
  have hn0 : n≠0 := by intro h; rw [h] at hn; simp [dot] at hn
  have hp := su2RightLinearTangent x hx n
  have hpp : dot (A n) (A n)=1 := (su2RightLinearNorm x hx n).trans hn
  have hpU := su2RightLinearTangent x hx u
  have hnpU : dot (A n) (A u)=0 := (su2RightLinearPairing x hx n u).trans hnu
  obtain ⟨W,hW,_⟩ := actualRestrictedDualInverseGeneral F x (A n) y hx hp hpp hy (A u) hpU hnpU
  obtain ⟨w,hw⟩ := su2RightLinearSurjectiveTangent x W hx hW.1
  have hnw : dot n w=0 := by rw [←su2RightLinearPairing x hx n w,hw]; exact hW.2.1
  have hform := su2OrientedPlaneSpan n e f w hn he hf hef hor hnw
  have hH : 0<H := by
    unfold H
    rw [←actualBodyRightSupportIdentity F hF x hx n]
    have hpne := su2RightLinearNonzero x hx n hn0
    exact supportPositiveAtTangent F x (A n) hx hp hpne
      (supportSetsBounded F x (A n) hx hp hpne (A n))
  have hg : ∀ z, dot n z=0 → dot w z=H*su2BodyGram F x y u z := by
    intro z hz
    have hs := hW.2.2.2 (A z) (su2RightLinearTangent x hx z)
      ((su2RightLinearPairing x hx n z).trans hz)
    rw [←hw,su2RightLinearPairing x hx w z,
      show support F.F x (A n)=H from actualBodyRightSupportIdentity F hF x hx n] at hs
    change su2BodyGram F x y u z=dot w z/H at hs
    field_simp [ne_of_gt hH] at hs
    linarith
  have hb : ∀ z, dot n z=0 → su2BodyHessian F n w z=dot u z := by
    intro z hz
    rw [actualSU2BodyHessianRegistration F hF x hx n w z hn0,hw]
    rw [hW.2.2.1 (A z) (su2RightLinearTangent x hx z)
      ((su2RightLinearPairing x hx n z).trans hz),su2RightLinearPairing x hx]
  have hrow : ∀ z, dot n z=0 →
      H*(su2BodyHessian F n e z*su2BodyGram F x y u e+
        su2BodyHessian F n f z*su2BodyGram F x y u f)=dot u z := by
    intro z hz
    have h := hb z hz
    rw [hform,dotSwapActual e w,dotSwapActual f w,hg e hne,hg f hnf] at h
    unfold su2BodyHessian at h
    rw [map_add,map_smul,map_smul,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at h
    change H*(su2BodyHessian F n e z*su2BodyGram F x y u e+
      su2BodyHessian F n f z*su2BodyGram F x y u f)=dot u z
    unfold su2BodyHessian
    linear_combination h
  exact ⟨hrow e hne,hrow f hnf⟩

theorem actualSU2NormalGramDeterminant (F : SphereMetric (QIndex 1)) (hF : SpInvariant F)
    (x y : Vec (QIndex 1)) (hx : OnSphere x) (n e f : Vec (Fin 3))
    (hn : dot n n=1) (he : dot e e=1) (hf : dot f f=1)
    (hef : dot e f=0) (hor : su2BodyCross e f=n)
    (hne : dot n e=0) (hnf : dot n f=0)
    (hy : DualVelocity F x (su2BodyRightLinear x n) y) :
    let H := bodySupport F n
    let B := su2BodyHessian F n
    let G := su2BodyGram F x y
    H^2*(B e e*B f f-B e f*B f e)*(G e e*G f f-G e f*G f e)=1 := by
  obtain ⟨h11,h21⟩ := su2BodyNormalInverseRow F hF x y hx n e f e hn he hf hef hor hne hnf hne hy
  obtain ⟨h12,h22⟩ := su2BodyNormalInverseRow F hF x y hx n e f f hn he hf hef hor hne hnf hnf hy
  have hfe : dot f e=0 := by rw [dotSwapActual,hef]
  rw [he] at h11
  rw [hef] at h21
  rw [hfe] at h12
  rw [hf] at h22
  convert su2GramDetAlgebra _ _ _ _ _ _ _ _ _ h11 h21 h12 h22 using 1; ring

end
end HomogeneousRanders
