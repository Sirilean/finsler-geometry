import HomogeneousRanders.ActualQuaternionicScalarFinalReduction

/-! Explicit standard quaternionic action to the final ambient
navigation matrix, for the scalar and normalized constant cases.
No classification of abstract transitive groups is used here. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem actualQuaternionicConstantNavigation {k n : ℕ} (hk : 1≤k)
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (hK : ConstantFlag (4*k-1) F 1) (e : QIndex k≃Fin n) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, ∃ b : ℝ,
      Skew A ∧ ConstantLength A b ∧ 0≤b ∧ b<1 ∧
      NavigationSupport (actualReindexedMetric F e).F A := by
  obtain ⟨w,⟨hw,hwn,hW⟩,_⟩ := actualQuaternionicConstantRigidity k hk F hF hK
  exact actualQuaternionicSupportNavigation e F w hw hwn hW

theorem actualQuaternionicScalarNavigation {k n : ℕ} (hk : 1≤k)
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (hK : ScalarFlag (4*k-1) F) (e : QIndex k≃Fin n) :
    ∃ s>0,∃ A : Matrix (Fin n) (Fin n) ℝ, ∃ b : ℝ,
      ConstantFlag (4*k-1) F (s^2) ∧ Skew A ∧ ConstantLength A b ∧ 0≤b ∧ b<1 ∧
      ∀ x p,OnSphere x→Tangent x p→
        support (actualReindexedMetric F e).F x p=s*(roundLength p+dot p (ambientAct A x)) := by
  obtain ⟨s,hs,hC,w,hw,hwn,hW⟩ := actualQuaternionicScalarRigidity k hk F hF hK
  let G := actualScaledSphereMetric F s hs
  have hWG : ∀ x p,OnSphere x→Tangent x p→
      support G.F x p=roundLength p+dot p (rightAct x w) := by
    intro x p hx hp
    rw [actualSupportMetricScale F s hs x p hx hp,hW x p hx hp,
      ←mul_assoc,inv_mul_cancel₀ hs.ne',one_mul]
  obtain ⟨A,b,hA,hB,hb0,hb1,hS⟩ := actualQuaternionicSupportNavigation e G w hw hwn hWG
  refine ⟨s,hs,A,b,hC,hA,hB,hb0,hb1,?_⟩
  intro x p hx hp
  let E := actualVecReindex e
  have hx' : OnSphere (E.symm x) := by
    have h := actualVecReindexDot e (E.symm x) (E.symm x)
    rw [E.apply_symm_apply] at h
    exact h.symm.trans hx
  have hp' : Tangent (E.symm x) (E.symm p) := by
    have h := actualVecReindexDot e (E.symm x) (E.symm p)
    rw [E.apply_symm_apply,E.apply_symm_apply] at h
    exact h.symm.trans hp
  have hh := hS x p hx hp
  rw [←show E (E.symm x)=x from E.apply_symm_apply x,←show E (E.symm p)=p from E.apply_symm_apply p,
    actualReindexSupport,actualSupportMetricScale F s hs _ _ hx' hp'] at hh
  have hh' := congrArg (fun t : ℝ=>s*t) hh
  dsimp only at hh'
  rw [←mul_assoc,mul_inv_cancel₀ hs.ne',one_mul,E.apply_symm_apply,E.apply_symm_apply] at hh'
  have he := actualReindexSupport F e (E.symm x) (E.symm p)
  rw [E.apply_symm_apply,E.apply_symm_apply] at he
  exact he.trans hh'

end
end HomogeneousRanders
