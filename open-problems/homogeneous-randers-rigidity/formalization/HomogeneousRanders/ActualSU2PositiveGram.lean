import HomogeneousRanders.ActualInitialGramFactorization

/-! The actual original Killing pair has positive fundamental
Gram at all times. This follows from true round orthogonality
and strong convexity, via an explicit second-vector projection;
we do not assume positivity of the determinant polynomial. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem fibreHessianLinearCombination {ι : Type*} [Fintype ι]
    (F : Vec ι → Vec ι → ℝ) (x y U V W Z : Vec ι) (a b c d : ℝ) :
    fibreHessian F x y (a • U+b • V) (c • W+d • Z)=
      a*c*fibreHessian F x y U W+a*d*fibreHessian F x y U Z+
      b*c*fibreHessian F x y V W+b*d*fibreHessian F x y V Z := by
  unfold fibreHessian
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem actualSU2KillingRoundPairing (x : Vec (QIndex 1)) (hx : OnSphere x)
    (u w : Vec (Fin 3)) :
    dot (su2MovingKilling u x) (su2MovingKilling w x)=dot u w := by
  have hX : Q4.sqNorm (getQ1 x)=1 := by rw [getQ1Norm];exact hx
  unfold su2MovingKilling
  rw [←su2KillingBodyRepresentation x hx u,←su2KillingBodyRepresentation x hx w,
    su2RightLinearPairing x hx,mixedConjugationPairing,hX,one_pow,one_mul]

theorem actualSU2KillingGramPositive (F : SphereMetric (QIndex 1))
    (γ : ℝ → Vec (QIndex 1)) (hγ : UnitGeodesic 3 F γ)
    (u w : Vec (Fin 3)) (hu : dot u u=1) (hw : dot w w=1) (huw : dot u w=0)
    (t : ℝ) :
    let G := fun a b => su2KillingGramAlong F γ a b t
    0<G u u ∧ G u w=G w u ∧ 0<G u u*G w w-(G u w)^2 := by
  let J := su2MovingKilling u (γ t)
  let K := su2MovingKilling w (γ t)
  let G := fibreHessian F.F (γ t) (deriv γ t)
  obtain ⟨hx,hy,hyu⟩ := hγ.2.1 t
  have hyv : deriv γ t≠0 := by intro h;rw [h,F.zero _ hx] at hyu;norm_num at hyu
  have hJ : Tangent (γ t) J := qIsotropyFieldTangent _ _ (imag3Imaginary u) _
  have hK : Tangent (γ t) K := qIsotropyFieldTangent _ _ (imag3Imaginary w) _
  have hJJ : dot J J=1 := (actualSU2KillingRoundPairing (γ t) hx u u).trans hu
  have hKK : dot K K=1 := (actualSU2KillingRoundPairing (γ t) hx w w).trans hw
  have hJK : dot J K=0 := (actualSU2KillingRoundPairing (γ t) hx u w).trans huw
  have hKJ : dot K J=0 := by rw [dotSwapActual,hJK]
  have hJn : J≠0 := by intro h;rw [h] at hJJ;simp [dot] at hJJ
  have hGJ : 0<G J J := F.strongConvex _ _ _ hx hy hyv hJ hJn
  have hsym : G J K=G K J := actualPrimalHessianSymm F _ _ _ _ hx hy hyv
  let W := K-(G J K/G J J) • J
  have hWt : Tangent (γ t) W := by
    change dot (γ t) (K-(G J K/G J J) • J)=0
    rw [dotSubRight,dotSmulRight,show dot (γ t) K=0 from hK,
      show dot (γ t) J=0 from hJ,mul_zero,sub_zero]
  have hWn : W≠0 := by
    intro he
    have hh := congrArg (fun z => dot z K) he
    change dot (K-(G J K/G J J) • J) K=dot 0 K at hh
    rw [dotSubLeft,dotSmulLeft,hKK,hJK,mul_zero,sub_zero] at hh
    simp [dot] at hh
  have hWp : 0<G W W := F.strongConvex _ _ _ hx hy hyv hWt hWn
  have hWe : W=(-G J K/G J J) • J+(1:ℝ) • K := by
    change K-(G J K/G J J) • J=_
    rw [one_smul,neg_div,neg_smul]
    abel
  rw [hWe] at hWp
  change 0<fibreHessian F.F (γ t) (deriv γ t)
    ((-G J K/G J J) • J+(1:ℝ) • K) ((-G J K/G J J) • J+(1:ℝ) • K) at hWp
  rw [fibreHessianLinearCombination] at hWp
  change 0<(-G J K/G J J)*(-G J K/G J J)*G J J+
    (-G J K/G J J)*1*G J K+1*(-G J K/G J J)*G K J+1*1*G K K at hWp
  rw [←hsym] at hWp
  have he : (-G J K/G J J)*(-G J K/G J J)*G J J+
    (-G J K/G J J)*1*G J K+1*(-G J K/G J J)*G J K+1*1*G K K=
    (G J J*G K K-(G J K)^2)/G J J := by field_simp [ne_of_gt hGJ];ring
  rw [he] at hWp
  refine ⟨hGJ,hsym,?_⟩
  exact (div_pos_iff_of_pos_right hGJ).mp hWp

end
end HomogeneousRanders
