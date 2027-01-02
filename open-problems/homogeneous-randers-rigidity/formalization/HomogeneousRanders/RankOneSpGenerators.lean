import HomogeneousRanders.ActualMixedHamiltonVelocity

/-! Rank-one imaginary Sp generators suffice to detect every
actual tangent vector. This avoids postulating the full Lie
algebra action or an unidentified spanning family. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem qIsotropyFieldScaleLine {k : ℕ} (e z : Vec (QIndex k)) (ξ : Q4) (a : ℝ) :
    qIsotropyField (fromReal (a • e)) ξ z=a^2 • qIsotropyField (fromReal e) ξ z := by
  rw [fromRealScale]
  unfold qIsotropyField
  rw [qHermScaleLeft]
  funext ij
  rcases ij with ⟨i,j⟩
  fin_cases j <;>
    simp [qRight,qVecScale,Q4.scale,Q4.mul,toReal,Pi.smul_apply,smul_eq_mul] <;> ring

theorem qIsotropyFieldAtOwnLine {k : ℕ} (x : Vec (QIndex k)) (ξ : Q4)
    (hx : OnSphere x) :
    qIsotropyField (fromReal x) ξ x=rightAct x ξ := by
  unfold qIsotropyField rightAct
  rw [qHermUnitFromSphere x hx,Q4.mulOne]
  rfl

theorem qHermAddRealLeft {k : ℕ} (x y z : Vec (QIndex k)) :
    qHerm (fromReal (x+y)) (fromReal z)=
      Q4.add (qHerm (fromReal x) (fromReal z)) (qHerm (fromReal y) (fromReal z)) := by
  rw [fromRealAdd,qHermAddLeft]

theorem qHermSelfActual {k : ℕ} (x : Vec (QIndex k)) :
    qHerm (fromReal x) (fromReal x)=Q4.realQ (dot x x) := by
  have h := qHermSelfReal (fromReal x)
  have hr := congrArg Q4.r h
  rw [qHermRealPart] at hr
  rw [h]
  exact congrArg Q4.realQ (show (∑ i, (fromReal x i).sqNorm) = dot x x by simpa [Q4.realQ,Q4.scale,Q4.one] using hr.symm)

theorem rankOneSpGeneratorPairing {k : ℕ} (e x w : Vec (QIndex k)) (ξ : Q4) :
    dot w (qIsotropyField (fromReal e) ξ x)=
      (Q4.mul (qHerm (fromReal w) (fromReal e))
        (Q4.mul ξ (qHerm (fromReal e) (fromReal x)))).r := by
  rw [←qHermRealPart]
  unfold qIsotropyField
  rw [quaternionRealRoundTrip,qHermRightScalar]

theorem rankOneSpGeneratorRightCommutes {k : ℕ} (e : QVec k) (ξ ζ : Q4)
    (z : Vec (QIndex k)) :
    qIsotropyField e ξ (rightAct z ζ)=rightAct (qIsotropyField e ξ z) ζ := by
  unfold qIsotropyField rightAct
  rw [quaternionRealRoundTrip,quaternionRealRoundTrip]
  rw [show (fun i => Q4.mul (fromReal z i) ζ) = qRight (fromReal z) ζ from rfl,qHermRightScalar]
  congr 1
  funext i
  simp [qRight,Q4.mulAssoc]

theorem rankOneSpGeneratorSkew {k : ℕ} (e : QVec k) (ξ : Q4)
    (hξ : Q4.Imaginary ξ) (u w : Vec (QIndex k)) :
    dot (qIsotropyField e ξ u) w= -dot u (qIsotropyField e ξ w) := by
  rw [←qHermRealPart,←qHermRealPart]
  unfold qIsotropyField
  rw [quaternionRealRoundTrip,quaternionRealRoundTrip,qHermLeftScalar,qHermRightScalar]
  rw [←qHermConj e (fromReal u)]
  have h0 : ξ.r=0 := hξ
  simp [Q4.mul,Q4.conj,h0]
  ring

theorem allRankOneSpGeneratorTangentTest {k : ℕ} (x w : Vec (QIndex k))
    (hx : OnSphere x) (hw : Tangent x w)
    (h : ∀ e : QVec k, qHerm e e=Q4.one → ∀ ξ,
      Q4.Imaginary ξ → Q4.sqNorm ξ=1 → dot w (qIsotropyField e ξ x)=0) : w=0 := by
  have hAnyE : ∀ e : Vec (QIndex k), ∀ ξ, Q4.Imaginary ξ → Q4.sqNorm ξ=1 →
      dot w (qIsotropyField (fromReal e) ξ x)=0 := by
    intro e ξ hξ hξ1
    by_cases he : e=0
    · have he' : (fromReal e)=qVecScale 0 (fromReal x) := by
        rw [he,←fromRealScale,zero_smul]
      rw [he',←fromRealScale,qIsotropyFieldScaleLine,dotSmulRight]
      norm_num
    · let a := (roundLength e)⁻¹
      have ha : 0<a := inv_pos.mpr (roundLengthPositive e he)
      have hunit : OnSphere (a • e) := normalizedRoundDirection e he
      have hh := h (fromReal (a • e)) (qHermUnitFromSphere _ hunit) ξ hξ hξ1
      rw [qIsotropyFieldScaleLine,dotSmulRight] at hh
      exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (ne_of_gt ha))
  have hVert : qHerm (fromReal x) (fromReal w)=Q4.zero := by
    let i : Q4 := ⟨0,1,0,0⟩
    let j : Q4 := ⟨0,0,1,0⟩
    let k₀ : Q4 := ⟨0,0,0,1⟩
    have hi := hAnyE x i (by rfl) (by norm_num [i,Q4.sqNorm,Q4.ip])
    have hj := hAnyE x j (by rfl) (by norm_num [j,Q4.sqNorm,Q4.ip])
    have hk := hAnyE x k₀ (by rfl) (by norm_num [k₀,Q4.sqNorm,Q4.ip])
    rw [qIsotropyFieldAtOwnLine x i hx,←qMomentPairingActual] at hi
    rw [qIsotropyFieldAtOwnLine x j hx,←qMomentPairingActual] at hj
    rw [qIsotropyFieldAtOwnLine x k₀ hx,←qMomentPairingActual] at hk
    apply Q4.extCoordinates
    · simpa [Q4.zero,qHermRealPart] using hw
    · simpa [Q4.ip,i,Q4.zero] using hi
    · simpa [Q4.ip,j,Q4.zero] using hj
    · simpa [Q4.ip,k₀,Q4.zero] using hk
  have hVert' : qHerm (fromReal w) (fromReal x)=Q4.zero := by
    rw [←qHermConj,hVert,Q4.conjZero]
  let i : Q4 := ⟨0,1,0,0⟩
  let e := x+rightAct w i
  have heX : qHerm (fromReal e) (fromReal x)=Q4.one := by
    rw [show e=x+rightAct w i from rfl,qHermAddRealLeft,qHermLeftRightActionActual,
      qHermUnitFromSphere x hx,hVert']
    apply Q4.extCoordinates <;> simp [Q4.add,Q4.mul,Q4.zero,Q4.one]
  have hwE : qHerm (fromReal w) (fromReal e)=Q4.mul (Q4.realQ (dot w w)) i := by
    rw [show e=x+rightAct w i from rfl,qHermAddRealRight,qHermRightActionActual,hVert',qHermSelfActual]
    apply Q4.extCoordinates <;> simp [Q4.add,Q4.zero]
  have hh := hAnyE e i (by rfl) (by norm_num [i,Q4.sqNorm,Q4.ip])
  rw [rankOneSpGeneratorPairing,heX,hwE] at hh
  have hzero : dot w w=0 := by simpa [Q4.mul,Q4.realQ,Q4.one,Q4.scale,i] using hh
  exact roundDotSelfZero _ hzero

end
end HomogeneousRanders
