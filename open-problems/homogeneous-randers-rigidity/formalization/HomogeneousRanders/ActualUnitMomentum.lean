import HomogeneousRanders.MixedInitialGram

/-!
# Actual momentum of a unit Finsler velocity

The momentum is the projected primal energy derivative. Euler
homogeneity proves it nonzero; injectivity of the actual Legendre
gradient and support normalization yield its true dual relation.
There is no freely chosen momentum in the geometry.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

def primalMomentum {ι : Type*} [Fintype ι] (F : SphereMetric ι)
    (x y : Vec ι) : Vec ι :=
  tangentProjection x (roundGradient (fderiv ℝ (energy F.F x) y))

def roundUnitMomentum {ι : Type*} [Fintype ι] (F : SphereMetric ι)
    (x y : Vec ι) : Vec ι :=
  (roundLength (primalMomentum F x y))⁻¹ • primalMomentum F x y

theorem primalMomentumPairing {ι : Type*} [Fintype ι] (F : SphereMetric ι)
    (x y u : Vec ι) (hx : OnSphere x) (hu : Tangent x u) :
    dot (primalMomentum F x y) u=fderiv ℝ (energy F.F x) y u := by
  unfold primalMomentum
  rw [normalProjectionPairing x _ u hx hu,roundGradientPairing]

theorem actualUnitMomentumNonzero {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x y : Vec ι) (hx : OnSphere x)
    (hy : Tangent x y) (hunit : F.F x y=1) :
    primalMomentum F x y≠0 := by
  have hyn : y≠0 := by intro h; rw [h,F.zero x hx] at hunit; norm_num at hunit
  have he : dot (primalMomentum F x y) y=1 := by
    rw [primalMomentumPairing F x y y hx hy,energyEulerActual F x y hx hy hyn]
    unfold energy
    rw [hunit]
    ring
  intro h
  rw [h] at he
  simp [dot] at he

theorem actualUnitMomentumLegendre {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x y : Vec ι) (hx : OnSphere x)
    (hy : Tangent x y) (hunit : F.F x y=1) :
    Tangent x (primalMomentum F x y) ∧
      support F.F x (primalMomentum F x y)=1 ∧
      dot (primalMomentum F x y) y=1 := by
  let Y : tangentSubmodule x := ⟨y,hy⟩
  let P := intrinsicGradient F x hx Y
  have hp : P.val≠0 := actualUnitMomentumNonzero F x y hx hy hunit
  have hyn : Y.val≠0 := by
    intro h; change y=0 at h
    rw [h,F.zero x hx] at hunit
    norm_num at hunit
  have hs := actualIntrinsicInverseSpec F x hx P hp
  have he : actualIntrinsicInverse F x hx P=Y :=
    intrinsicGradientInjectiveSlit F x hx (actualIntrinsicInverse F x hx P) Y hs.1 hyn hs.2.2
  rw [he] at hs
  have hpair := actualInversePairing F x hx P hp
  rw [he,←hs.2.1] at hpair
  change dot (primalMomentum F x y) y=(F.F x y)^2 at hpair
  rw [hunit] at hpair
  exact ⟨P.property,hs.2.1.symm.trans hunit,by simpa using hpair⟩

theorem actualRoundUnitMomentumDualVelocity {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x y : Vec ι) (hx : OnSphere x)
    (hy : Tangent x y) (hunit : F.F x y=1) :
    let p := roundUnitMomentum F x y
    Tangent x p ∧ dot p p=1 ∧ DualVelocity F x p y := by
  let P := primalMomentum F x y
  let R := roundLength P
  let p := roundUnitMomentum F x y
  have hP := actualUnitMomentumLegendre F x y hx hy hunit
  have hpne : P≠0 := actualUnitMomentumNonzero F x y hx hy hunit
  have hR : 0<R := roundLengthPositive P hpne
  have hp : Tangent x p := tangentScaled x P R⁻¹ hP.1
  have hpn : p≠0 := smul_ne_zero (inv_ne_zero (ne_of_gt hR)) hpne
  have hunitp : dot p p=1 := normalizedRoundDirection P hpne
  have hpm : dot p y=support F.F x p := by
    change dot (R⁻¹ • P) y=support F.F x (R⁻¹ • P)
    rw [dotSmulLeft,supportHomogeneousPositive F x P _ (inv_pos.mpr hR) hx hP.1 hpne,hP.2.1,hP.2.2]
  have hd := (actualAmbientSupportSmooth F x p hx hp hpn).differentiableAt (by simp)
  refine ⟨hp,hunitp,hy,hunit,?_⟩
  intro u hu
  exact (supportDifferentialAtActualMax F x p y hx hp hpn hy hunit.le hpm hd u).trans (dotSwapActual u y)

end
end HomogeneousRanders
