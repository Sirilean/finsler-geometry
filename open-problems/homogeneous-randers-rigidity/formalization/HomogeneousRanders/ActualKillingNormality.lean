import HomogeneousRanders.ActualGlobalKillingMomentum

/-!
# Normality of every actual isotropy field

The genuine conserved momentum vanishes because the isotropy field
vanishes at the initial basepoint. Its pairing with the normalized
actual momentum is consequently zero. Arbitrary imaginary
generators follow from their unit normalization, not just the
three displayed basis vectors.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem qIsotropyFieldScale {k : ℕ} (e : QVec k) (ξ : Q4) (a : ℝ)
    (z : Vec (QIndex k)) :
    qIsotropyField e (Q4.scale a ξ) z=a • qIsotropyField e ξ z := by
  funext ij
  rcases ij with ⟨i,j⟩
  fin_cases j <;>
    simp [qIsotropyField,qRight,Q4.scale,Q4.mul,toReal] <;> ring

theorem qIsotropyFieldZero {k : ℕ} (e : QVec k) (z : Vec (QIndex k)) :
    qIsotropyField e Q4.zero z=0 := by
  funext ij
  rcases ij with ⟨i,j⟩
  fin_cases j <;> simp [qIsotropyField,qRight,Q4.zero,Q4.mul,toReal]

theorem qScaleNormSquare (a : ℝ) (ξ : Q4) :
    Q4.sqNorm (Q4.scale a ξ)=a^2*Q4.sqNorm ξ := by
  simp [Q4.sqNorm,Q4.ip,Q4.scale]
  ring

theorem actualIsotropyMomentumZero {k : ℕ}
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (n : ℕ) (hAtlas : HasAtlas (ι:=QIndex k) n)
    (e : QVec k) (he : qHerm e e=Q4.one)
    (γ : ℝ → Vec (QIndex k)) (hγ : UnitGeodesic n F γ)
    (hzero : qHerm e (fromReal (γ 0))=Q4.zero)
    (ξ : Q4) (hξ : Q4.Imaginary ξ) :
    ∀ t, fderiv ℝ (energy F.F (γ t)) (deriv γ t) (qIsotropyField e ξ (γ t))=0 := by
  intro t
  by_cases hξ0 : ξ=Q4.zero
  · rw [hξ0,qIsotropyFieldZero,map_zero]
  · let r := Real.sqrt (Q4.sqNorm ξ)
    have hr : 0<r := Real.sqrt_pos.mpr
      (lt_of_le_of_ne (Q4.sqNormNonneg ξ) (fun h => hξ0 (qSquareNormZero ξ h.symm)))
    let u := Q4.scale r⁻¹ ξ
    have hu : Q4.Imaginary u := by change r⁻¹*ξ.r=0; rw [show ξ.r=0 from hξ,mul_zero]
    have hu1 : Q4.sqNorm u=1 := by
      unfold u
      rw [qScaleNormSquare,←Real.sq_sqrt (Q4.sqNormNonneg ξ)]
      field_simp [ne_of_gt hr]
      rfl
    have hξu : ξ=Q4.scale r u := by
      unfold u
      apply Q4.extCoordinates <;> simp [Q4.scale] <;> field_simp [ne_of_gt hr]
    have h := actualQuaternionicKillingMomentumConstant F hF n hAtlas e he u hu hu1 γ hγ t
    rw [qIsotropyVanishing e (γ 0) u hzero,map_zero] at h
    rw [hξu,qIsotropyFieldScale,map_smul,h,smul_zero]

theorem actualIsotropyNormalMomentum {k : ℕ}
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (n : ℕ) (hAtlas : HasAtlas (ι:=QIndex k) n)
    (e : QVec k) (he : qHerm e e=Q4.one)
    (γ : ℝ → Vec (QIndex k)) (hγ : UnitGeodesic n F γ)
    (hzero : qHerm e (fromReal (γ 0))=Q4.zero)
    (ξ : Q4) (hξ : Q4.Imaginary ξ) :
    ∀ t, dot (roundUnitMomentum F (γ t) (deriv γ t)) (qIsotropyField e ξ (γ t))=0 := by
  intro t
  have ht := hγ.2.1 t
  have hm := actualIsotropyMomentumZero F hF n hAtlas e he γ hγ hzero ξ hξ t
  unfold roundUnitMomentum
  rw [dotSmulLeft,primalMomentumPairing F (γ t) (deriv γ t) _ ht.1
    (qIsotropyFieldTangent e ξ hξ (γ t)),hm,mul_zero]

theorem actualIsotropyNormalHessian {k : ℕ}
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (n : ℕ) (hAtlas : HasAtlas (ι:=QIndex k) n)
    (e : QVec k) (he : qHerm e e=Q4.one)
    (γ : ℝ → Vec (QIndex k)) (hγ : UnitGeodesic n F γ)
    (hzero : qHerm e (fromReal (γ 0))=Q4.zero)
    (ξ : Q4) (hξ : Q4.Imaginary ξ) :
    ∀ t, fibreHessian F.F (γ t) (deriv γ t) (deriv γ t) (qIsotropyField e ξ (γ t))=0 := by
  intro t
  have ht := hγ.2.1 t
  have hγn : deriv γ t≠0 := by
    intro h
    have hu := ht.2.2
    rw [h,F.zero _ ht.1] at hu
    norm_num at hu
  rw [energyHessianEulerActual F (γ t) (deriv γ t) _ ht.1 ht.2.1
    (qIsotropyFieldTangent e ξ hξ _) hγn]
  exact actualIsotropyMomentumZero F hF n hAtlas e he γ hγ hzero ξ hξ t

end
end HomogeneousRanders
