import HomogeneousRanders.MixedHamiltonianChain

/-!
# Intrinsic tangent gradient and Hessian map

To use the inverse function theorem, remove the arbitrary ambient
normal extension: the actual tangent space is a finite-dimensional
submodule, and the two differential maps are represented by the
round pairing followed by the exact tangent projection.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators

def tangentSubmodule {ι : Type*} [Fintype ι] (x : Vec ι) : Submodule ℝ (Vec ι) where
  carrier := tangentSpace x
  zero_mem' := by simp [tangentSpace,Tangent,dot]
  add_mem' := by
    intro a b ha hb
    change dot x a=0 at ha
    change dot x b=0 at hb
    change dot x (a+b)=0
    rw [dotAddRight,ha,hb,add_zero]
  smul_mem' := by
    intro r a ha
    change dot x a=0 at ha
    change dot x (r • a)=0
    rw [dotSmulRight,ha,mul_zero]

def ambientBasis {ι : Type*} [DecidableEq ι] (i : ι) : Vec ι :=
  fun j => if j=i then 1 else 0

theorem ambientBasisExpansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : Vec ι) : (∑ i, u i • ambientBasis i)=u := by
  funext j
  simp [ambientBasis,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite]

/-- Round representation of a continuous linear scalar functional. -/
def roundGradient {ι : Type*} [Fintype ι] (A : Vec ι →L[ℝ] ℝ) : Vec ι :=
  fun i => by classical exact A (ambientBasis i)

theorem roundGradientPairing {ι : Type*} [Fintype ι]
    (A : Vec ι →L[ℝ] ℝ) (u : Vec ι) :
    dot (roundGradient A) u=A u := by
  classical
  conv_rhs => rw [←ambientBasisExpansion u,map_sum]
  simp [roundGradient,dot,map_smul,smul_eq_mul,mul_comm]

def intrinsicGradient {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x : Vec ι) (hx : OnSphere x)
    (y : tangentSubmodule x) : tangentSubmodule x :=
  ⟨tangentProjection x (roundGradient (fderiv ℝ (energy F.F x) y.val)),
    normalProjectionNormal _ _ hx⟩

theorem intrinsicGradientPairing {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x : Vec ι) (hx : OnSphere x)
    (y u : tangentSubmodule x) :
    dot (intrinsicGradient F x hx y).val u.val=
      fderiv ℝ (energy F.F x) y.val u.val := by
  change dot (tangentProjection x (roundGradient (fderiv ℝ (energy F.F x) y.val))) u.val=_
  rw [normalProjectionPairing x _ u.val hx u.property,roundGradientPairing]

def intrinsicHessianMap {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x : Vec ι) (hx : OnSphere x)
    (y : tangentSubmodule x) : tangentSubmodule x →ₗ[ℝ] tangentSubmodule x where
  toFun u :=
    ⟨tangentProjection x (roundGradient (fderiv ℝ (fderiv ℝ (energy F.F x)) y.val u.val)),
      normalProjectionNormal _ _ hx⟩
  map_add' := by
    intro u w
    apply Subtype.ext
    change tangentProjection x (roundGradient (fderiv ℝ (fderiv ℝ (energy F.F x)) y.val (u.val+w.val))) =
      tangentProjection x (roundGradient (fderiv ℝ (fderiv ℝ (energy F.F x)) y.val u.val))+
      tangentProjection x (roundGradient (fderiv ℝ (fderiv ℝ (energy F.F x)) y.val w.val))
    rw [map_add]
    have hG : ∀ A B : Vec ι →L[ℝ] ℝ, roundGradient (A+B)=roundGradient A+roundGradient B := by
      intro A B; funext i; rfl
    rw [hG,normalProjectionFormula _ _ hx,normalProjectionFormula _ _ hx,normalProjectionFormula _ _ hx,
      dotAddRight,add_smul]
    abel
  map_smul' := by
    intro a u
    apply Subtype.ext
    change tangentProjection x (roundGradient (fderiv ℝ (fderiv ℝ (energy F.F x)) y.val (a • u.val))) =
      a • tangentProjection x (roundGradient (fderiv ℝ (fderiv ℝ (energy F.F x)) y.val u.val))
    rw [map_smul]
    have hG : ∀ A : Vec ι →L[ℝ] ℝ, roundGradient (a • A)=a • roundGradient A := by
      intro A; funext i; rfl
    rw [hG,normalProjectionFormula _ _ hx,normalProjectionFormula _ _ hx,
      dotSmulRight,smul_sub,smul_smul]

theorem intrinsicHessianPairing {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x : Vec ι) (hx : OnSphere x)
    (y u w : tangentSubmodule x) :
    dot (intrinsicHessianMap F x hx y u).val w.val=
      fibreHessian F.F x y.val u.val w.val := by
  change dot (tangentProjection x (roundGradient (fderiv ℝ (fderiv ℝ (energy F.F x)) y.val u.val))) w.val=_
  rw [normalProjectionPairing x _ w.val hx w.property,roundGradientPairing]
  rfl

/-- The actual Hessian linear map on the intrinsic tangent submodule
has trivial kernel, by the given positive Hessian property. -/
theorem intrinsicHessianInjective {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x : Vec ι) (hx : OnSphere x)
    (y : tangentSubmodule x) (hyn : y.val≠0) :
    Function.Injective (intrinsicHessianMap F x hx y) := by
  apply (LinearMap.ker_eq_bot.mp ?_)
  rw [Submodule.eq_bot_iff]
  intro u hu
  change intrinsicHessianMap F x hx y u=0 at hu
  by_contra hu0
  have hun : u.val≠0 := fun he => hu0 (Subtype.ext he)
  have hp := F.strongConvex x y.val u.val hx y.property hyn u.property hun
  rw [←intrinsicHessianPairing F x hx y u u,hu] at hp
  simp [dot] at hp

/-- Thus the intrinsic Hessian has an actual finite-dimensional
linear inverse; no invertibility of the unconstrained ambient
Hessian is assumed. -/
def intrinsicHessianEquiv {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x : Vec ι) (hx : OnSphere x)
    (y : tangentSubmodule x) (hyn : y.val≠0) :
    tangentSubmodule x ≃ₗ[ℝ] tangentSubmodule x :=
  LinearEquiv.ofBijective (intrinsicHessianMap F x hx y)
    ⟨intrinsicHessianInjective F x hx y hyn,
      (LinearMap.injective_iff_surjective).mp (intrinsicHessianInjective F x hx y hyn)⟩

end
end HomogeneousRanders
