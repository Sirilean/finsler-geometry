import HomogeneousRanders.ActualOrthogonalSupportNorm

/-! The concrete path of right scalar rotations is a path of
actual original Finsler isometries, not only round linear maps. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff

def actualRightLinear {k : ℕ} (a : Q4) : Vec (QIndex k)→ₗ[ℝ]Vec (QIndex k) where
  toFun x := rightAct x a
  map_add' x y := rightActAddActual x y a
  map_smul' r x := rightActScaleActual x a r

theorem actualQuaternionicRightWindIsometry {k : ℕ}
    (F : SphereMetric (QIndex k)) (w a : Q4)
    (hNav : ∀ x p,OnSphere x→Tangent x p→
      support F.F x p=roundLength p+dot p (rightAct x w))
    (hA : Q4.sqNorm a=1) (hC : Q4.mul a w=Q4.mul w a)
    (x y : Vec (QIndex k)) (hx : OnSphere x) (hy : Tangent x y) :
    F.F (rightAct x a) (rightAct y a)=F.F x y := by
  let R := actualRightLinear (k:=k) a
  have hR : ∀ x y,dot (R x) (R y)=dot x y := actualRightUnitOrthogonal a hA
  have hS : ∀ x p,OnSphere x→Tangent x p→support F.F (R x) (R p)=support F.F x p := by
    intro x p hx hp
    have hx' : OnSphere (R x) := by change dot (R x) (R x)=1;rwa [hR]
    have hp' : Tangent (R x) (R p) := by change dot (R x) (R p)=0;rwa [hR]
    rw [hNav _ _ hx' hp',hNav _ _ hx hp]
    have he : rightAct (R x) w=R (rightAct x w) := by
      change rightAct (rightAct x a) w=rightAct (rightAct x w) a
      rw [actualRightActionComposition,actualRightActionComposition,hC]
    rw [he,hR]
    unfold roundLength
    rw [hR]
  exact actualOrthogonalSupportPreservesNorm F R hR hS x y hx hy

theorem actualQuaternionicStrictIsometryPath {k : ℕ} (hk : 1≤k)
    (F : SphereMetric (QIndex k)) (w : Q4) (hw : Q4.Imaginary w)
    (hNav : ∀ x p,OnSphere x→Tangent x p→
      support F.F x p=roundLength p+dot p (rightAct x w)) :
    ∃ ξ : Q4,
      (∀ t : ℝ,∀ x y : Vec (QIndex k),OnSphere x→Tangent x y→
        F.F (rightAct x (qUnitPhase ξ t)) (rightAct y (qUnitPhase ξ t))=F.F x y) ∧
      (∀ x : Vec (QIndex k),Continuous (fun t:ℝ=>rightAct x (qUnitPhase ξ t))) ∧
      (∀ x : Vec (QIndex k),rightAct x (qUnitPhase ξ 0)=x) ∧
      ¬∃ A : QMat k,∀ x : Vec (QIndex k),spAct A x=rightAct x (qUnitPhase ξ (Real.pi/2)) := by
  obtain ⟨ξ,hξ,hξN,hξw⟩ := actualWindCommutingImaginaryAxis w hw
  refine ⟨ξ,?_,?_,?_,?_⟩
  · intro t x y hx hy
    exact actualQuaternionicRightWindIsometry F w _ hNav (qUnitPhaseNorm ξ hξ hξN t)
      (actualQuaternionicRightPhaseCommutesWind ξ w hξw t) x y hx hy
  · intro x
    apply continuous_pi
    rintro ⟨i,j⟩
    fin_cases j <;> simp [rightAct,toReal,fromReal,qUnitPhase,Q4.add,Q4.scale,Q4.realQ,Q4.mul] <;> fun_prop
  · intro x
    rw [qUnitPhaseZero]
    unfold rightAct
    simp_rw [Q4.mulOne]
    exact realQuaternionRoundTrip x
  · have he : qUnitPhase ξ (Real.pi/2)=ξ := by
      apply Q4.extCoordinates <;> simp [qUnitPhase,Q4.add,Q4.realQ,Q4.scale,Real.sin_pi_div_two,Real.cos_pi_div_two]
    rw [he]
    exact actualRightImaginaryUnitNotLeftMatrix hk ξ hξ hξN

end
end HomogeneousRanders
