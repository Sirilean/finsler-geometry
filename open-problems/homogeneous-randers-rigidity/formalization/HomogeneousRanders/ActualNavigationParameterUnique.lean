import HomogeneousRanders.ActualNavigationFullIsometry

/-! The normalized navigation speed is intrinsic. Pullback
covectors are transported by the real tangent inverse, using
the round representative of an actual linear functional.
The even support part is round length and odd part is wind.
Their maximum ratio is b, so two models of the same F have
equal b without assuming their coordinate transition is linear. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Set
variable {m : ℕ}

theorem actualPullbackSupportPairing
    (F : SphereMetric (Fin m)) (D : SphereDiffeomorphism (Fin m))
    (x p q : Vec (Fin m)) (hx : OnSphere x)
    (hq : ∀ y,Tangent x y→dot p y=dot q (fderiv ℝ D.f x y)) :
    support (pullbackNorm F D) x p=support F.F (D.f x) q := by
  unfold support
  congr 1
  ext z
  constructor
  · rintro ⟨y,hy,hyF,rfl⟩
    exact ⟨fderiv ℝ D.f x y,actualSphereDiffeomorphismDerivativeTangent D x y hx hy,
      hyF,hq y hy⟩
  · rintro ⟨w,hw,hwF,rfl⟩
    let y := fderiv ℝ D.inv (D.f x) w
    have hy : Tangent x y := by
      have ht := actualSphereDiffeomorphismDerivativeTangent
        (actualSphereDiffeomorphismInverse D) (D.f x) w (D.intoSphere x hx) hw
      change Tangent (D.inv (D.f x)) y at ht
      rwa [D.leftInverse x hx] at ht
    have he : fderiv ℝ D.f x y=w := actualSphereDiffeomorphismDerivativeRightInverse D x w hx hw
    refine ⟨y,hy,?_,?_⟩
    · change F.F (D.f x) (fderiv ℝ D.f x y)≤1
      rw [he];exact hwF
    · rw [hq y hy,he]

theorem actualPullbackCovectorTransport
    (F : SphereMetric (Fin m)) (D E : SphereDiffeomorphism (Fin m))
    (x p : Vec (Fin m)) (hx : OnSphere x) :
    ∃ z q,OnSphere z ∧ Tangent z q ∧
      support (pullbackNorm F D) x p=support (pullbackNorm F E) z q ∧
      support (pullbackNorm F D) x (-p)=support (pullbackNorm F E) z (-q) := by
  let y := D.f x
  let z := E.inv y
  let L := fderiv ℝ D.inv y
  let R := fderiv ℝ E.f z
  let Q := tangentProjection y (roundGradient ((dotCLM p).comp L))
  let q := tangentProjection z (roundGradient ((dotCLM Q).comp R))
  have hy := D.intoSphere x hx
  have hz := E.invIntoSphere y hy
  have hEy : E.f z=y := E.rightInverse y hy
  have hDQ (w : Vec (Fin m)) (hw : Tangent x w) :
      dot p w=dot Q (fderiv ℝ D.f x w) := by
    unfold Q
    rw [normalProjectionPairing _ _ _ hy (actualSphereDiffeomorphismDerivativeTangent D x w hx hw),
      roundGradientPairing]
    change dot p w=dotCLM p (L (fderiv ℝ D.f x w))
    rw [show L (fderiv ℝ D.f x w)=w from actualSphereDiffeomorphismDerivativeLeftInverse D x w hx hw,
      dotCLM_apply,dotComm w p]
  have hEq (v : Vec (Fin m)) (hv : Tangent z v) :
      dot q v=dot Q (fderiv ℝ E.f z v) := by
    unfold q
    rw [normalProjectionPairing _ _ _ hz hv,roundGradientPairing]
    change dotCLM Q (R v)=dot Q (R v)
    rw [dotCLM_apply,dotComm (R v) Q]
  have hDn (w : Vec (Fin m)) (hw : Tangent x w) :
      dot (-p) w=dot (-Q) (fderiv ℝ D.f x w) := by
    simp only [←neg_one_smul ℝ p,←neg_one_smul ℝ Q,dotSmulLeft]
    rw [hDQ w hw]
  have hEn (v : Vec (Fin m)) (hv : Tangent z v) :
      dot (-q) v=dot (-Q) (fderiv ℝ E.f z v) := by
    simp only [←neg_one_smul ℝ q,←neg_one_smul ℝ Q,dotSmulLeft]
    rw [hEq v hv]
  refine ⟨z,q,hz,normalProjectionNormal _ _ hz,?_,?_⟩
  · rw [actualPullbackSupportPairing F D x p Q hx hDQ,
      actualPullbackSupportPairing F E z q Q hz hEq,hEy]
  · rw [actualPullbackSupportPairing F D x (-p) (-Q) hx hDn,
      actualPullbackSupportPairing F E z (-q) (-Q) hz hEn,hEy]

theorem actualNavigationSpeedLe
    (F : SphereMetric (Fin (m+1))) (D E : SphereDiffeomorphism (Fin (m+1)))
    (A B : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (b d : ℝ)
    (hA : Skew A) (hAl : ConstantLength A b) (hb : 0≤b)
    (hB : Skew B) (hBl : ConstantLength B d) (hd : 0≤d)
    (hNavA : NavigationSupport (pullbackNorm F D) A)
    (hNavB : NavigationSupport (pullbackNorm F E) B) : b≤d := by
  by_cases hb0 : b=0
  · rwa [hb0]
  have hbp : 0<b := lt_of_le_of_ne hb (Ne.symm hb0)
  let x : Vec (Fin (m+1)) := localBasis 0
  let p := ambientAct A x
  have hx : OnSphere x := actualCoordinateBasisSphere _
  have hp : Tangent x p := actualNavigationWindTangent A hA x
  have hpp : dot p p=b^2 := by
    rw [navigationWindLengthPairing A b hAl,show dot x x=1 from hx,mul_one]
  have hplen : roundLength p=b := by
    unfold roundLength;rw [hpp,Real.sqrt_sq_eq_abs,abs_of_nonneg hb]
  obtain ⟨z,q,hz,hq,hplus,hminus⟩ := actualPullbackCovectorTransport F D E x p hx
  have hpn : Tangent x (-p) := by
    change dot x (-p)=0
    rw [←neg_one_smul ℝ p,dotSmulRight,show dot x p=0 from hp,mul_zero]
  have hqn : Tangent z (-q) := by
    change dot z (-q)=0
    rw [←neg_one_smul ℝ q,dotSmulRight,show dot z q=0 from hq,mul_zero]
  rw [hNavA x p hx hp,hNavB z q hz hq] at hplus
  rw [hNavA x (-p) hx hpn,hNavB z (-q) hz hqn,actualRoundLengthNeg,actualRoundLengthNeg,
    ←neg_one_smul ℝ p,←neg_one_smul ℝ q,dotSmulLeft,dotSmulLeft] at hminus
  have heven : roundLength q=b := by rw [hplen] at hplus hminus;linarith
  have hodd : dot (ambientAct B q) z= -(b^2) := by
    rw [navigationWindSkewPairing B hB]
    change roundLength p+dot p p=roundLength q+dot q (ambientAct B z) at hplus
    rw [hplen,hpp,heven] at hplus
    linarith
  have hBlen : roundLength (ambientAct B z)=d := by
    unfold roundLength
    rw [navigationWindLengthPairing B d hBl,show dot z z=1 from hz,mul_one,
      Real.sqrt_sq_eq_abs,abs_of_nonneg hd]
  have hCS := actualRoundCauchySchwarz q (ambientAct B z)
  rw [heven,hBlen] at hCS
  rw [navigationWindSkewPairing B hB,neg_inj] at hodd
  rw [hodd] at hCS
  apply (le_of_mul_le_mul_left ?_ hbp)
  simpa [pow_two] using hCS

theorem actualNavigationParameterUnique : NavigationParameterUniqueGoal := by
  intro m hm F D E A B b d hA hAl hb hb1 hB hBl hd hd1 hNavA hNavB
  exact le_antisymm
    (actualNavigationSpeedLe F D E A B b d hA hAl hb hB hBl hd hNavA hNavB)
    (actualNavigationSpeedLe F E D B A d b hB hBl hd hA hAl hb hNavB hNavA)

end
end HomogeneousRanders
