import HomogeneousRanders.ActualQuaternionicNavigationMatrix
import HomogeneousRanders.ActualNavigationCurvatureConverse

/-! The exact remaining dependency of the quaternionic scalar theorem
is the genuine navigation curvature converse. All
its other mathematical parts, including the scale, the original
support relation, imaginary wind and strict bound, are already
produced. This reduction is not counted as proving the final
claim while NavigationConverseGoal is unproved. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem actualQuaternionicScalarReduction
    (hNavigation : NavigationConverseGoal) : QuaternionicScalarGoal := by
  intro k hk F hF hflag
  obtain ⟨s,hs,w,hw,hwN,hW⟩ := actualQuaternionicScalarSupport hk F hF hflag
  let G := actualScaledSphereMetric F s hs
  have hWG : ∀ x p,OnSphere x→Tangent x p→
      support G.F x p=roundLength p+dot p (rightAct x w) := by
    intro x p hx hp
    rw [actualSupportMetricScale F s hs x p hx hp,hW x p hx hp,
      ←mul_assoc,inv_mul_cancel₀ hs.ne',one_mul]
  let m := 4*k-1
  have hm : 1<m := by omega
  let e : QIndex k≃Fin (m+1) := Fintype.equivFinOfCardEq (by simp [QIndex,m];omega)
  obtain ⟨A,b,hA,hB,hb0,hb1,hSupport⟩ := actualQuaternionicSupportNavigation e G w hw hwN hWG
  have hR := (hNavigation m hm (actualReindexedMetric G e) A b hA hB hb0 hb1 hSupport).2
  have hG := actualReindexConstantFlag (actualReindexedMetric G e) e.symm 1 hR
  rw [actualReindexedMetricInverse] at hG
  have hFcurv := (actualConstantFlagMetricScaleIff m F s hs 1).mp hG
  rw [mul_one] at hFcurv
  exact ⟨s,hs,hFcurv,w,hw,hwN,hW⟩


theorem actualQuaternionicScalarRigidity : QuaternionicScalarGoal := by
  intro k hk F hF hflag
  obtain ⟨s,hs,w,hw,hwN,hW⟩ := actualQuaternionicScalarSupport hk F hF hflag
  let G := actualScaledSphereMetric F s hs
  have hWG : ∀ x p,OnSphere x→Tangent x p→
      support G.F x p=roundLength p+dot p (rightAct x w) := by
    intro x p hx hp
    rw [actualSupportMetricScale F s hs x p hx hp,hW x p hx hp,
      ←mul_assoc,inv_mul_cancel₀ hs.ne',one_mul]
  let m := 4*k-1
  have hm : 1<m := by omega
  let e : QIndex k≃Fin (m+1) := Fintype.equivFinOfCardEq (by simp [QIndex,m];omega)
  obtain ⟨A,b,hA,hB,hb0,hb1,hSupport⟩ := actualQuaternionicSupportNavigation e G w hw hwN hWG
  have hR := actualNavigationConverseConstantFlag (actualReindexedMetric G e) A b hA hB hSupport
    (actualReindexAtlas e hflag.1)
  have hG := actualReindexConstantFlag (actualReindexedMetric G e) e.symm 1 hR
  rw [actualReindexedMetricInverse] at hG
  have hFcurv := (actualConstantFlagMetricScaleIff m F s hs 1).mp hG
  rw [mul_one] at hFcurv
  exact ⟨s,hs,hFcurv,w,hw,hwN,hW⟩


end
end HomogeneousRanders
