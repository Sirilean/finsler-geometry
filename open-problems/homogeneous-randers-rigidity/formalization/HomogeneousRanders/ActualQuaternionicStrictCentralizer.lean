import HomogeneousRanders.ActualStandardSphereClassification

/-! The original standard left Sp(k) is strictly smaller than the
identity-connected orthogonal wind centralizer. Construct a genuine
continuous right-quaternionic phase in the centralizer and prove
its imaginary half-turn cannot be any left quaternionic matrix. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators

theorem actualRightActionComposition {k : ℕ} (x : Vec (QIndex k)) (a b : Q4) :
    rightAct (rightAct x a) b=rightAct x (Q4.mul a b) := by
  unfold rightAct
  rw [quaternionRealRoundTrip]
  congr 1
  funext i
  exact Q4.mulAssoc _ _ _

theorem actualSpRightCommute {k : ℕ} (A : QMat k) (x : Vec (QIndex k)) (a : Q4) :
    spAct A (rightAct x a)=rightAct (spAct A x) a := by
  unfold spAct rightAct
  simp only [quaternionRealRoundTrip]
  congr 1
  funext i
  unfold qAct
  rw [←qSumMulRight]
  congr 1
  funext j
  exact (Q4.mulAssoc _ _ _).symm

theorem actualRightActionFaithful {k : ℕ} (hk : 1≤k) (a b : Q4)
    (h : ∀ x : Vec (QIndex k),rightAct x a=rightAct x b) :
    a=b := by
  let e : QVec k := fun _=>Q4.one
  have he := congrArg (fun z=>fromReal z ⟨0,by omega⟩) (h (toReal e))
  unfold rightAct at he
  simp only [quaternionRealRoundTrip] at he
  simpa [e,Q4.oneMul] using he

theorem actualImaginaryUnitNotCentral (ξ : Q4) (hξ : Q4.Imaginary ξ)
    (hu : Q4.sqNorm ξ=1) :
    ∃ a : Q4,Q4.mul ξ a≠Q4.mul a ξ := by
  by_contra! h
  have hi := h ⟨0,1,0,0⟩
  have hj := h ⟨0,0,1,0⟩
  have e1 := congrArg Q4.i hj
  have e2 := congrArg Q4.j hi
  have e3 := congrArg Q4.k hi
  simp [Q4.mul] at e1 e2 e3
  have hk : ξ.k=0 := by linarith
  have hj0 : ξ.j=0 := by linarith
  have e4 := congrArg Q4.k hj
  simp [Q4.mul] at e4
  have hi0 : ξ.i=0 := by linarith
  unfold Q4.sqNorm Q4.ip at hu
  rw [show ξ.r=0 from hξ,hi0,hj0,hk] at hu
  norm_num at hu

theorem actualRightImaginaryUnitNotLeftMatrix {k : ℕ} (hk : 1≤k) (ξ : Q4)
    (hξ : Q4.Imaginary ξ) (hu : Q4.sqNorm ξ=1) :
    ¬∃ A : QMat k,∀ x : Vec (QIndex k),spAct A x=rightAct x ξ := by
  rintro ⟨A,hA⟩
  obtain ⟨a,ha⟩ := actualImaginaryUnitNotCentral ξ hξ hu
  apply ha
  apply actualRightActionFaithful hk
  intro x
  have h := actualSpRightCommute A x a
  rw [hA,hA,actualRightActionComposition,actualRightActionComposition] at h
  exact h.symm

theorem actualWindCommutingImaginaryAxis (w : Q4) (hw : Q4.Imaginary w) :
    ∃ ξ : Q4,Q4.Imaginary ξ ∧ Q4.sqNorm ξ=1 ∧ Q4.mul ξ w=Q4.mul w ξ := by
  by_cases h : w=Q4.zero
  · subst w
    exact ⟨⟨0,1,0,0⟩,rfl,by norm_num [Q4.sqNorm,Q4.ip],by rw [Q4.mulZero,Q4.zeroMul]⟩
  · let r := Real.sqrt (Q4.sqNorm w)
    have hn : 0<Q4.sqNorm w := by
      have hh := Q4.sqNormNonneg w
      by_contra! h0
      have hz : Q4.sqNorm w=0 := le_antisymm h0 hh
      unfold Q4.sqNorm Q4.ip at hz
      have hr : w.r=0 := by nlinarith [sq_nonneg w.i,sq_nonneg w.j,sq_nonneg w.k]
      have hi : w.i=0 := by nlinarith [sq_nonneg w.r,sq_nonneg w.j,sq_nonneg w.k]
      have hj : w.j=0 := by nlinarith [sq_nonneg w.r,sq_nonneg w.i,sq_nonneg w.k]
      have hk : w.k=0 := by nlinarith [sq_nonneg w.r,sq_nonneg w.i,sq_nonneg w.j]
      exact h (Q4.extCoordinates hr hi hj hk)
    have hr : 0<r := Real.sqrt_pos.2 hn
    refine ⟨Q4.scale r⁻¹ w,?_,?_,?_⟩
    · change r⁻¹*w.r=0
      rw [show w.r=0 from hw,mul_zero]
    · rw [Q4.sqNormScale,←Real.sq_sqrt hn.le]
      change r⁻¹^2*r^2=1
      field_simp [hr.ne']
    · rw [Q4.mulScaleLeft,Q4.mulScaleRight]

theorem actualQuaternionicRightPhaseCommutesWind (ξ w : Q4)
    (h : Q4.mul ξ w=Q4.mul w ξ) (t : ℝ) :
    Q4.mul (qUnitPhase ξ t) w=Q4.mul w (qUnitPhase ξ t) := by
  unfold qUnitPhase
  rw [Q4.mulAddLeft,Q4.mulAddRight,Q4.mulScaleLeft,Q4.mulScaleRight,h]
  congr 1
  apply Q4.extCoordinates <;> simp [Q4.realQ,Q4.scale,Q4.one,Q4.mul] <;> ring

theorem actualRightUnitOrthogonal {k : ℕ} (a : Q4) (ha : Q4.sqNorm a=1)
    (x y : Vec (QIndex k)) : dot (rightAct x a) (rightAct y a)=dot x y := by
  have h := realRightActionNorm (x+y) a
  rw [rightActAddActual,dotAddLeft,dotAddRight,dotAddRight,dotAddLeft,dotAddRight,dotAddRight,
    realRightActionNorm,realRightActionNorm,ha,mul_one,mul_one,mul_one,
    dotSwapActual (rightAct y a) (rightAct x a),dotSwapActual y x] at h
  linarith

theorem actualQuaternionicStrictWindCentralizerPath {k : ℕ} (hk : 1≤k)
    (w : Q4) (hw : Q4.Imaginary w) :
    ∃ ξ : Q4,
      (∀ t : ℝ,∀ x y : Vec (QIndex k),
        dot (rightAct x (qUnitPhase ξ t)) (rightAct y (qUnitPhase ξ t))=dot x y) ∧
      (∀ t : ℝ,∀ x : Vec (QIndex k),
        rightAct (rightAct x w) (qUnitPhase ξ t)=rightAct (rightAct x (qUnitPhase ξ t)) w) ∧
      (∀ x : Vec (QIndex k),Continuous (fun t:ℝ=>rightAct x (qUnitPhase ξ t))) ∧
      (∀ x : Vec (QIndex k),rightAct x (qUnitPhase ξ 0)=x) ∧
      ¬∃ A : QMat k,∀ x : Vec (QIndex k),spAct A x=rightAct x (qUnitPhase ξ (Real.pi/2)) := by
  obtain ⟨ξ,hξ,hξN,hξw⟩ := actualWindCommutingImaginaryAxis w hw
  refine ⟨ξ,?_,?_,?_,?_,?_⟩
  · intro t x y
    exact actualRightUnitOrthogonal _ (qUnitPhaseNorm _ hξ hξN t) x y
  · intro t x
    rw [actualRightActionComposition,actualRightActionComposition,actualQuaternionicRightPhaseCommutesWind ξ w hξw]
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
