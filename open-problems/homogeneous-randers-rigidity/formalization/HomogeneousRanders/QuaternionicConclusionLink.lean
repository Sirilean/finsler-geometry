import HomogeneousRanders.RadialEndpoint

/-!
# Final algebraic extension to the quaternionic navigation support

Once the actual unit direction support formula is established,
positive homogeneity extends it to all tangent covectors. Positivity
forces the actual wind norm to be strictly less than one, and the
vertical test directions prove uniqueness. The curvature proof of
that unit direction formula is still separate.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators

theorem realRightActionNorm {k : ℕ} (x : Vec (QIndex k)) (w : Q4) :
    dot (rightAct x w) (rightAct x w)=dot x x*Q4.sqNorm w := by
  rw [realQuaternionPairing,realQuaternionPairing]
  unfold rightAct
  rw [quaternionRealRoundTrip]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact Q4.sqNormMul _ _

theorem realRightActionAddWeight {k : ℕ} (x : Vec (QIndex k)) (a b : Q4) :
    rightAct x (Q4.add a b)=rightAct x a+rightAct x b := by
  unfold rightAct
  rw [←toRealAdd]
  congr 1
  funext i
  apply Q4.extCoordinates <;> simp [qVecAdd,Q4.mul,Q4.add] <;> ring

theorem realRightActionNegWeight {k : ℕ} (x : Vec (QIndex k)) (a : Q4) :
    rightAct x (Q4.neg a)= -rightAct x a := by
  funext ij
  rcases ij with ⟨i,j⟩
  fin_cases j <;> simp [rightAct,toReal,Q4.mul,Q4.neg] <;> ring

theorem realRightActionSubWeight {k : ℕ} (x : Vec (QIndex k)) (a b : Q4) :
    rightAct x (Q4.sub a b)=rightAct x a-rightAct x b := by
  unfold Q4.sub
  rw [realRightActionAddWeight,realRightActionNegWeight,sub_eq_add_neg]

theorem qSquareNormZero (w : Q4) (h : Q4.sqNorm w=0) : w=Q4.zero := by
  simp only [Q4.sqNorm,Q4.ip] at h
  apply Q4.extCoordinates <;> simp only [Q4.zero] <;>
    nlinarith [sq_nonneg w.r,sq_nonneg w.i,sq_nonneg w.j,sq_nonneg w.k]

theorem qImaginarySubtract (a b : Q4) (ha : Q4.Imaginary a) (hb : Q4.Imaginary b) :
    Q4.Imaginary (Q4.sub a b) := by
  change a.r + -b.r=0
  rw [show a.r=0 from ha,show b.r=0 from hb,neg_zero,add_zero]

theorem qWindTangent {k : ℕ} (x : Vec (QIndex k)) (w : Q4)
    (hw : Q4.Imaginary w) : Tangent x (rightAct x w) := by
  have h := rightActSkewActual x x w hw
  rw [dotSwapActual (rightAct x w) x] at h
  exact by change dot x (rightAct x w)=0; linarith

theorem qWindStrictlySubunit {k : ℕ} (F : SphereMetric (QIndex k))
    (x : Vec (QIndex k)) (hx : OnSphere x)
    (w : Q4) (hw : Q4.Imaginary w)
    (he : ∀ p, Tangent x p → support F.F x p=roundLength p+dot p (rightAct x w)) :
    Q4.sqNorm w<1 := by
  by_contra! hbad
  let y := rightAct x w
  have hyy : dot y y=Q4.sqNorm w := by
    unfold y
    rw [realRightActionNorm,show dot x x=1 from hx,one_mul]
  have hyn : y≠0 := by intro h; rw [h] at hyy; simp [dot] at hyy; linarith
  let p := -y
  have hpn : p≠0 := neg_ne_zero.mpr hyn
  have hpy : Tangent x y := qWindTangent x w hw
  have hp : Tangent x p := by
    unfold p
    have := tangentScaled x y (-1:ℝ) hpy
    simpa using this
  have hpos := supportPositiveAtTangent F x p hx hp hpn
    (supportSetsBounded F x p hx hp hpn p)
  rw [he p hp] at hpos
  have hpp : dot p p=dot y y := by
    unfold p
    simp [dot]
  have hpair : dot p y=-dot y y := by
    unfold p
    simp [dot,Finset.sum_neg_distrib]
  change 0<roundLength p+dot p y at hpos
  rw [roundLength,hpp,hyy,hpair,hyy] at hpos
  have hroot := Real.sq_sqrt (Q4.sqNormNonneg w)
  have hge : 1≤Real.sqrt (Q4.sqNorm w) := by
    by_contra! hlt
    nlinarith [Real.sqrt_nonneg (Q4.sqNorm w)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hge) (Real.sqrt_nonneg (Q4.sqNorm w))]

/-- The same support determines at most one imaginary wind: evaluate
the difference formula on the difference vertical vector. -/
theorem qWindUnique {k : ℕ} (F : SphereMetric (QIndex k))
    (x : Vec (QIndex k)) (hx : OnSphere x) (a b : Q4)
    (ha : Q4.Imaginary a) (hb : Q4.Imaginary b)
    (hA : ∀ p, Tangent x p → support F.F x p=roundLength p+dot p (rightAct x a))
    (hB : ∀ p, Tangent x p → support F.F x p=roundLength p+dot p (rightAct x b)) :
    a=b := by
  let w := Q4.sub a b
  let y := rightAct x w
  have hy : Tangent x y := qWindTangent x w (qImaginarySubtract a b ha hb)
  have he := (hA y hy).symm.trans (hB y hy)
  have hpair : dot y (rightAct x a)=dot y (rightAct x b) := by linarith
  have hyy : dot y y=0 := by
    change dot y (rightAct x (Q4.sub a b))=0
    rw [realRightActionSubWeight,dotSubRight,hpair,sub_self]
  have hnorm := realRightActionNorm x w
  rw [show dot x x=1 from hx,one_mul] at hnorm
  have hw0 : w=Q4.zero := qSquareNormZero w (by change dot y y=Q4.sqNorm w at hnorm; linarith)
  unfold w Q4.sub Q4.add Q4.neg at hw0
  apply Q4.extCoordinates <;> injection hw0 <;> linarith

theorem quaternionicUnitSupportExtension {k : ℕ}
    (F : SphereMetric (QIndex k)) (w : Q4)
    (h : ∀ x n, OnSphere x → Tangent x n → dot n n=1 →
      support F.F x n=1+dot n (rightAct x w)) :
    ∀ x p, OnSphere x → Tangent x p →
      support F.F x p=roundLength p+dot p (rightAct x w) := by
  intro x p hx hp
  by_cases hpn : p=0
  · subst p
    have hs : support F.F x 0=0 := by
      unfold support
      have he : {z : ℝ | ∃ y : Vec (QIndex k), Tangent x y ∧ F.F x y≤1 ∧ z=dot (0 : Vec (QIndex k)) y}={0} := by
        ext z
        constructor
        · rintro ⟨y,hy,hyF,he⟩
          simpa [dot] using he
        · intro hz
          have hz0 : z=0 := by simpa using hz
          exact ⟨0,by simp [Tangent,dot],by rw [F.zero x hx]; norm_num,by simp [hz0,dot]⟩
      rw [he,csSup_singleton]
    rw [hs]
    simp [roundLength,dot]
  · let R := roundLength p
    let n := R⁻¹ • p
    have hR : 0<R := roundLengthPositive p hpn
    have hn : Tangent x n := tangentScaled x p _ hp
    have hnn : dot n n=1 := normalizedRoundDirection p hpn
    have hne : n≠0 := smul_ne_zero (inv_ne_zero (ne_of_gt hR)) hpn
    have hm := supportHomogeneousPositive F x n R hR hx hn hne
    have he : R • n=p := by unfold n; rw [smul_smul,mul_inv_cancel₀ (ne_of_gt hR),one_smul]
    rw [he,h x n hx hn hnn] at hm
    have hpair : dot p (rightAct x w)=R*dot n (rightAct x w) := by rw [←he,dotSmulLeft]
    change support F.F x p=R+dot p (rightAct x w)
    rw [hpair]
    linarith

theorem quaternionicBaseXUnit {k : ℕ} (hk : 1≤k) :
    OnSphere (baseX hk) := by
  classical
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin 4 := 0
  have he : baseX hk=fun a => if a=(i,j) then (1:ℝ) else 0 := by
    funext a
    rcases a with ⟨u,v⟩
    have h1 : u.val=0 ↔ u=i := by
      constructor
      · intro h; exact Fin.ext h
      · intro h; rw [h]
    have h2 : v.val=0 ↔ v=j := by
      constructor
      · intro h; exact Fin.ext h
      · intro h; subst v; rfl
    simp [baseX,h1,h2,Prod.mk.injEq]
  unfold OnSphere dot
  rw [he]
  simp [mul_ite]

/-- This is the exact final connector, not the yet-unproved curvature
step establishing the hypothesis h. The actual original conclusion
is obtained, including the strict wind inequality and uniqueness. -/
theorem quaternionicConclusionFromUnitFormula {k : ℕ} (hk : 1≤k)
    (F : SphereMetric (QIndex k)) (w : Q4) (hw : Q4.Imaginary w)
    (h : ∀ x n, OnSphere x → Tangent x n → dot n n=1 →
      support F.F x n=1+dot n (rightAct x w)) :
    QuaternionicConclusion F := by
  have hfull := quaternionicUnitSupportExtension F w h
  let x := baseX hk
  have hx : OnSphere x := quaternionicBaseXUnit hk
  have hsmall := qWindStrictlySubunit F x hx w hw (fun p hp => hfull x p hx hp)
  refine ⟨w,⟨hw,hsmall,hfull⟩,?_⟩
  intro v hv
  exact qWindUnique F x hx v w hv.1 hw (fun p hp => hv.2.2 x p hx hp)
    (fun p hp => hfull x p hx hp)

end
end HomogeneousRanders
