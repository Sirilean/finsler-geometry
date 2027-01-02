import HomogeneousRanders.IntrinsicGradient

/-!
# Differentiating the intrinsic Legendre gradient

The gradient is a composition of the actual derivative of the
primal energy with two finite-dimensional linear maps. Its
derivative is the already proved invertible intrinsic Hessian.
This establishes the data for the local inverse function theorem
without assuming global ambient invertibility.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff

def roundGradientLinear {ι : Type*} [Fintype ι] :
    (Vec ι →L[ℝ] ℝ) →ₗ[ℝ] Vec ι where
  toFun := roundGradient
  map_add' := by intro A B; funext i; rfl
  map_smul' := by intro a A; funext i; rfl

def tangentProjectionLinear {ι : Type*} [Fintype ι] (x : Vec ι)
    (hx : OnSphere x) : Vec ι →ₗ[ℝ] tangentSubmodule x where
  toFun u := ⟨tangentProjection x u,normalProjectionNormal _ _ hx⟩
  map_add' := by
    intro u w
    apply Subtype.ext
    change tangentProjection x (u+w)=tangentProjection x u+tangentProjection x w
    rw [normalProjectionFormula _ _ hx,normalProjectionFormula _ _ hx,
      normalProjectionFormula _ _ hx,dotAddRight,add_smul]
    abel
  map_smul' := by
    intro a u
    apply Subtype.ext
    change tangentProjection x (a • u)=a • tangentProjection x u
    rw [normalProjectionFormula _ _ hx,normalProjectionFormula _ _ hx,
      dotSmulRight,smul_sub,smul_smul]

def tangentInclusionCLM {ι : Type*} [Fintype ι] (x : Vec ι) :
    tangentSubmodule x →L[ℝ] Vec ι :=
  (tangentSubmodule x).subtype.toContinuousLinearMap

theorem actualIntrinsicGradientDerivative {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x : Vec ι) (hx : OnSphere x)
    (y : tangentSubmodule x) (hyn : y.val≠0) :
    HasFDerivAt (intrinsicGradient F x hx)
      (intrinsicHessianMap F x hx y).toContinuousLinearMap y := by
  let I := tangentInclusionCLM x
  let G := (roundGradientLinear (ι:=ι)).toContinuousLinearMap
  let P := (tangentProjectionLinear x hx).toContinuousLinearMap
  let E := energy F.F x
  have hE := (fibreEnergyContDiffAt F x y.val hx y.property hyn).fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)
  have h1 := hE.hasFDerivAt.comp y I.hasFDerivAt
  have h2 := G.hasFDerivAt.comp y h1
  have h3 := P.hasFDerivAt.comp y h2
  have he : (fun z : tangentSubmodule x => P (G (fderiv ℝ E (I z))))=
      intrinsicGradient F x hx := by
    funext z
    rfl
  exact h3

/-- The derivative is the continuous linear equivalence coming from
the actual positive intrinsic Hessian. -/
theorem actualIntrinsicGradientDerivativeEquiv {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x : Vec ι) (hx : OnSphere x)
    (y : tangentSubmodule x) (hyn : y.val≠0) :
    HasFDerivAt (intrinsicGradient F x hx)
      (intrinsicHessianEquiv F x hx y hyn).toContinuousLinearEquiv.toContinuousLinearMap y := by
  convert actualIntrinsicGradientDerivative F x hx y hyn using 1

end
end HomogeneousRanders
