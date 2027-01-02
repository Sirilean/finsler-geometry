import HomogeneousRanders.UnitMomentumSmooth

/-!
# The original prescribed unit dual direction is the actual momentum

For y=grad H(p), the actual inverse primal-energy vector is
H(p)y. Positive degree-one derivative scaling therefore gives
primal momentum p/H(p), whose round normalization is exactly p.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem actualRoundMomentumOfDualVelocity {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p y : Vec ι)
    (hx : OnSphere x) (hp : Tangent x p) (hpp : dot p p=1)
    (hy : DualVelocity F x p y) :
    roundUnitMomentum F x y=p := by
  have hpne : p≠0 := by intro h; rw [h] at hpp; simp [dot] at hpp
  let P : tangentSubmodule x := ⟨p,hp⟩
  let H := support F.F x p
  let z := actualIntrinsicInverse F x hx P
  have hH : 0<H := supportPositiveAtTangent F x p hx hp hpne
    (supportSetsBounded F x p hx hp hpne p)
  let y₀ := H⁻¹ • z.val
  have hmax := actualInverseNormalizedMaximizer F x hx P hpne
  have hdual : DualVelocity F x p y₀ := by
    refine ⟨hmax.1,hmax.2.1,?_⟩
    intro u hu
    exact (supportDerivativeAtActualInverse F x hx P hpne u).trans (dotSwapActual u y₀)
  have hyy := dualVelocityUnique F x p y y₀ hy hdual
  have hz : z.val=H • y := by
    rw [hyy]
    change z.val=H • (H⁻¹ • z.val)
    rw [smul_smul,mul_inv_cancel₀ (ne_of_gt hH),one_smul]
  have hyn : y≠0 := by
    intro h
    have hunit := hy.2.1
    rw [h,F.zero x hx] at hunit
    norm_num at hunit
  have hs := actualIntrinsicInverseSpec F x hx P hpne
  let A := primalMomentum F x y
  have hAt : Tangent x A := normalProjectionNormal _ _ hx
  have he : H • A=p := by
    let AY : tangentSubmodule x := ⟨H • A,tangentScaled x A H hAt⟩
    have hpair : ∀ u : tangentSubmodule x, dot AY.val u.val=dot P.val u.val := by
      intro u
      change dot (H • A) u.val=dot p u.val
      rw [dotSmulLeft,primalMomentumPairing F x y u.val hx u.property,
        ←energyDerivativePositiveScale F x y u.val H hx hy.1 u.property hyn hH,←hz]
      have h := intrinsicGradientPairing F x hx z u
      rw [hs.2.2] at h
      exact h.symm
    exact congrArg Subtype.val (intrinsicCovectorPairingUnique AY P hpair)
  have hA : A=H⁻¹ • p := by
    rw [←he,smul_smul,inv_mul_cancel₀ (ne_of_gt hH),one_smul]
  have hR : roundLength p=1 := by rw [roundLength,hpp,Real.sqrt_one]
  have hRA : roundLength A=H⁻¹ := by
    rw [hA,roundLength,dotSmulLeft,dotSmulRight,hpp,mul_one,←sq,Real.sqrt_sq_eq_abs,
      abs_of_pos (inv_pos.mpr hH)]
  change (roundLength A)⁻¹ • A=p
  rw [hRA,hA,inv_inv,smul_smul,mul_inv_cancel₀ (ne_of_gt hH),one_smul]

end
end HomogeneousRanders
