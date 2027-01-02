import HomogeneousRanders.MixedSupportHessian

/-!
# Positive normal support Hessian

The actual dual energy Hessian is positive because it is the inverse
of the actual positive primal Hessian. Subtract a radial multiple
of the unit momentum to remove the rank-one gradient term; the
radial kernel leaves the support Hessian unchanged.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem actualDualEnergyHessianPositive {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x : Vec ι) (hx : OnSphere x)
    (p u : tangentSubmodule x) (hp : p.val≠0) (hu : u.val≠0) :
    0<((fderiv ℝ (fderiv ℝ (dualEnergy F x)) p.val) u.val) u.val := by
  let z := actualIntrinsicInverse F x hx p
  have hz := (actualIntrinsicInverseSpec F x hx p hp).1
  let E := intrinsicHessianEquiv F x hx z hz
  let w := E.symm u
  have hwu : intrinsicHessianMap F x hx z w=u := E.apply_symm_apply u
  have hwn : w.val≠0 := by
    intro he
    have hw0 : w=0 := Subtype.ext he
    rw [hw0,map_zero] at hwu
    exact hu (congrArg Subtype.val hwu.symm)
  have hpos := F.strongConvex x z.val w.val hx z.property hz w.property hwn
  rw [←intrinsicHessianPairing F x hx z w w,hwu] at hpos
  rw [actualDualFibreHessian F x hx p u u hp,actualInverseDerivativeEquiv F x hx p hp]
  exact hpos

theorem actualSupportHessianNormalPositive {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p W : Vec ι)
    (hx : OnSphere x) (hp : Tangent x p) (hpp : dot p p=1)
    (hW : Tangent x W) (hWp : dot p W=0) (hWn : W≠0) :
    0<supportHessian F x p W W := by
  have hpn : p≠0 := by intro h; rw [h] at hpp; simp [dot] at hpp
  let P : tangentSubmodule x := ⟨p,hp⟩
  let H := support F.F x p
  let z := actualIntrinsicInverse F x hx P
  let y := H⁻¹ • z.val
  have hH : 0<H := supportPositiveAtTangent F x p hx hp hpn
    (supportSetsBounded F x p hx hp hpn p)
  have hmax := actualInverseNormalizedMaximizer F x hx P hpn
  have hyp : dot p y=H := hmax.2.2
  let a := dot W y/H
  let U := W-a • p
  have hU : Tangent x U := by
    change dot x (W-a • p)=0
    rw [dotSubRight,dotSmulRight,show dot x W=0 from hW,show dot x p=0 from hp,mul_zero,sub_zero]
  have hUy : dot U y=0 := by
    unfold U a
    rw [dotSubLeft,dotSmulLeft,hyp]
    field_simp [ne_of_gt hH]
    ring
  have hUn : U≠0 := by
    intro he
    have hWform : W=a • p := sub_eq_zero.mp he
    have h0 := hWp
    rw [hWform,dotSmulRight,hpp,mul_one] at h0
    rw [h0,zero_smul] at hWform
    exact hWn hWform
  have hc := actualDualEnergyHessianPositive F x hx P ⟨U,hU⟩ hpn hUn
  rw [actualDualEnergyHessianSplit F x p U U hx hp hpn hU] at hc
  have hDer := supportDerivativeAtActualInverse F x hx P hpn U
  change fderiv ℝ (support F.F x) p U=dot U y at hDer
  rw [hDer,hUy,zero_mul,zero_add] at hc
  have hB : supportHessian F x p U U=supportHessian F x p W W := by
    have h1 := supportHessianRadialActual F x p U hx hp hU hpn
    have h2 := supportHessianRadialActual F x p W hx hp hW hpn
    have h3 : supportHessian F x p W p=0 := by
      rw [supportHessianSymmetricActual F x p W p hx hp hpn,h2]
    change supportHessian F x p (W-a • p) U=supportHessian F x p W W
    unfold supportHessian
    have hsub := map_sub (fderiv ℝ (fderiv ℝ (support F.F x)) p) W (a • p)
    rw [map_smul] at hsub
    rw [hsub,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    change ((fderiv ℝ (fderiv ℝ (support F.F x)) p) W) U-a*supportHessian F x p p U=_
    rw [h1,mul_zero,sub_zero]
    unfold U
    rw [map_sub,map_smul,smul_eq_mul]
    change supportHessian F x p W W-a*supportHessian F x p W p=_
    rw [h3,mul_zero,sub_zero]
    rfl
  rw [hB] at hc
  exact (mul_pos_iff_of_pos_left hH).mp hc

end
end HomogeneousRanders
