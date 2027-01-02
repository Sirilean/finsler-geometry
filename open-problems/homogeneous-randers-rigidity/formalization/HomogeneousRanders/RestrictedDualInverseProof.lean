import HomogeneousRanders.SupportHessianRadial

/-!
# Actual normal restricted inverse of the true dual Hessian

This connects the full first lemma of the paper to the original
Finsler hypotheses. No inverse of an ambient Hessian is used.
The inverse derivative is intrinsic, then the projection normal
to the unit covector gives the unique W of equation (2.1).
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem actualRestrictedDualInverseGeneral {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p y : Vec ι)
    (hx : OnSphere x) (hp : Tangent x p) (hpp : dot p p=1)
    (hy : DualVelocity F x p y) :
    ∀ Z, Tangent x Z → dot p Z=0 →
      ∃! W, Tangent x W ∧ dot p W=0 ∧
        (∀ V, Tangent x V → dot p V=0 →
          supportHessian F x p W V=dot Z V) ∧
        (∀ Z', Tangent x Z' → dot p Z'=0 →
          fibreHessian F.F x y Z Z'=dot W Z'/support F.F x p) := by
  intro Z hZ hZp
  have hpn : p≠0 := by intro h; rw [h] at hpp; simp [dot] at hpp
  let P : tangentSubmodule x := ⟨p,hp⟩
  let H := support F.F x p
  have hH : 0<H := supportPositiveAtTangent F x p hx hp hpn
    (supportSetsBounded F x p hx hp hpn p)
  let z := actualIntrinsicInverse F x hx P
  have hs := actualIntrinsicInverseSpec F x hx P hpn
  let y₀ := H⁻¹ • z.val
  have hmax := actualInverseNormalizedMaximizer F x hx P hpn
  have hy₀ : DualVelocity F x p y₀ := by
    refine ⟨hmax.1,hmax.2.1,?_⟩
    intro u hu
    have h := supportDerivativeAtActualInverse F x hx P hpn u
    change fderiv ℝ (support F.F x) p u=dot u y₀ at h
    exact h.trans (dotSwapActual u y₀)
  have hyy : y=y₀ := dualVelocityUnique F x p y y₀ hy hy₀
  have hzform : z.val=H • y := by
    rw [hyy]
    change z.val=H • (H⁻¹ • z.val)
    rw [smul_smul,mul_inv_cancel₀ (ne_of_gt hH),one_smul]
  have hyn : y≠0 := by
    intro h
    rw [h] at hzform
    simp at hzform
    exact hs.1 (congrArg Subtype.val hzform)
  let U : tangentSubmodule x := ⟨Z,hZ⟩
  let A := intrinsicHessianMap F x hx z
  let α := A U
  let W := H • tangentProjection p α.val
  have halphat : Tangent x α.val := α.property
  have hWplot : dot p W=0 := by
    unfold W
    rw [dotSmulRight,normalProjectionNormal _ _ hpp,mul_zero]
  have hWtan : Tangent x W := by
    change dot x (H • tangentProjection p α.val)=0
    rw [dotSmulRight,normalProjectionFormula p α.val hpp,dotSubRight,dotSmulRight,
      show dot x α.val=0 from halphat,show dot x p=0 from hp,mul_zero,sub_zero,mul_zero]
  have hαpair : ∀ V, Tangent x V →
      dot α.val V=fibreHessian F.F x y Z V := by
    intro V hV
    have h := intrinsicHessianPairing F x hx z U (⟨V,hV⟩ : tangentSubmodule x)
    change dot α.val V=fibreHessian F.F x z.val Z V at h
    rw [hzform,actualPrimalHessianScale F x y Z V H hx hy.1 hZ hV hyn hH] at h
    exact h
  have hαy : dot α.val y=0 := by
    rw [hαpair y hy.1,actualPrimalHessianSymm F x y Z y hx hy.1 hyn]
    have hEuler := energyHessianEulerActual F x y Z hx hy.1 hZ hyn
    rw [hEuler]
    have hE := energyDerivativePositiveScale F x y Z H hx hy.1 hZ hyn hH
    have hgrad := intrinsicGradientPairing F x hx z U
    rw [hs.2.2] at hgrad
    change dot p Z=fderiv ℝ (energy F.F x) z.val Z at hgrad
    rw [hzform,hE,hZp] at hgrad
    exact (mul_eq_zero.mp hgrad.symm).resolve_left (ne_of_gt hH)
  have hC : ∀ V, Tangent x V →
      ((fderiv ℝ (fderiv ℝ (dualEnergy F x)) p) α.val) V=dot Z V := by
    intro V hV
    have h := actualDualFibreHessian F x hx P α (⟨V,hV⟩ : tangentSubmodule x) hpn
    have hInv := actualInverseDerivativeEquiv F x hx P hpn
    rw [hInv] at h
    have he : ((intrinsicHessianEquiv F x hx z hs.1).toContinuousLinearEquiv.symm α)=U := by
      change (intrinsicHessianEquiv F x hx z hs.1).symm (A U)=U
      exact (intrinsicHessianEquiv F x hx z hs.1).symm_apply_apply U
    exact h.trans ((congrArg (fun a : tangentSubmodule x => dot V a.val) he).trans (dotSwapActual V Z))
  have hB : ∀ V, Tangent x V → supportHessian F x p W V=dot Z V := by
    intro V hV
    have hc := hC V hV
    rw [actualDualEnergyHessianSplit F x p α.val V hx hp hpn halphat] at hc
    rw [hy.2.2 α.val halphat,dotSwapActual y α.val,hαy,zero_mul,zero_add] at hc
    change H*supportHessian F x p α.val V=dot Z V at hc
    change supportHessian F x p (H • tangentProjection p α.val) V=dot Z V
    rw [normalProjectionFormula p α.val hpp]
    unfold supportHessian
    rw [map_smul,ContinuousLinearMap.smul_apply,map_sub,ContinuousLinearMap.sub_apply,
      map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
    have hrad := supportHessianRadialActual F x p V hx hp hV hpn
    change ((fderiv ℝ (fderiv ℝ (support F.F x)) p) p) V=0 at hrad
    rw [hrad,mul_zero,sub_zero]
    exact hc
  have hnormal : ∀ Z', Tangent x Z' → dot p Z'=0 →
      fibreHessian F.F x y Z Z'=dot W Z'/H := by
    intro Z' hZ' hZ'p
    rw [←hαpair Z' hZ']
    unfold W
    rw [dotSmulLeft,normalProjectionPairing p α.val Z' hpp hZ'p]
    field_simp [ne_of_gt hH]
  refine ⟨W,⟨hWtan,hWplot,fun V hV _ => hB V hV,hnormal⟩,?_⟩
  intro W' hW'
  let Q := W'-W
  have hQt : Tangent x Q := by
    change dot x (W'-W)=0
    rw [dotSubRight,show dot x W'=0 from hW'.1,show dot x W=0 from hWtan,sub_zero]
  have hQp : dot p Q=0 := by
    unfold Q
    rw [dotSubRight,hW'.2.1,hWplot,sub_zero]
  have he := (hW'.2.2.2 Q hQt hQp).symm.trans (hnormal Q hQt hQp)
  have hpair : dot W' Q=dot W Q := (div_left_inj' (ne_of_gt hH)).mp he
  have hzero : dot Q Q=0 := by
    unfold Q
    rw [dotSubLeft]
    change dot W' Q-dot W Q=0
    rw [hpair,sub_self]
  exact sub_eq_zero.mp (roundDotSelfZero Q hzero)

theorem actualRestrictedDualInverse : RestrictedDualInverseGoal := by
  intro n hn F x p y hx hp hpp hy
  exact actualRestrictedDualInverseGeneral F x p y hx hp hpp hy

end
end HomogeneousRanders
