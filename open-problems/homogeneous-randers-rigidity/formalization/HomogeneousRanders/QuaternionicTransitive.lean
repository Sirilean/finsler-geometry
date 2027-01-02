import HomogeneousRanders.QuaternionicUnitary
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# One quaternionic rank-line turn maps two unit vectors

For e≠f put u=e-f and B=<u,e>. The normalized line g=u/|u|
and phase a=-conj(B) B^{-1} give an actual quaternionic unitary
sending e to f. If <x,e>=<x,f>, the line is orthogonal to x,
so the transformation fixes x. This is a constructive proof of the
isotropy transitivity needed by the paper, not a group-action axiom.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace Q4

def realQ (r : ℝ) : Q4 := scale r one
def inv (q : Q4) : Q4 := scale (sqNorm q)⁻¹ (conj q)

theorem scaleScale (s t : ℝ) (q : Q4) :
    scale s (scale t q)=scale (s*t) q := by
  apply extCoordinates <;> simp [scale] <;> ring

theorem scaleOne (q : Q4) : scale 1 q=q := by
  apply extCoordinates <;> simp [scale]

theorem scaleNeg (t : ℝ) (q : Q4) : scale (-t) q=neg (scale t q) := by
  apply extCoordinates <;> simp [scale,neg]

theorem sqNormScale (t : ℝ) (q : Q4) : sqNorm (scale t q)=t^2*sqNorm q := by
  simp [sqNorm,ip,scale]
  ring

theorem sqNormNeg (q : Q4) : sqNorm (neg q)=sqNorm q := by
  simp [sqNorm,ip,neg]

theorem sqNormInv (q : Q4) (hq : sqNorm q≠0) :
    sqNorm (inv q)=(sqNorm q)⁻¹ := by
  unfold inv
  rw [sqNormScale,sqNormConj]
  field_simp [hq]

theorem invMul (q : Q4) (hq : sqNorm q≠0) : mul (inv q) q=one := by
  unfold inv
  rw [mulScaleLeft,conjMulSelf,scaleScale,inv_mul_cancel₀ hq,scaleOne]

theorem realMultiplyLeft (t : ℝ) (q : Q4) :
    mul (realQ t) q=scale t q := by
  unfold realQ
  rw [mulScaleLeft,oneMul]

theorem realMultiplyRight (t : ℝ) (q : Q4) :
    mul q (realQ t)=scale t q := by
  unfold realQ
  rw [mulScaleRight,mulOne]

theorem conjSub (a b : Q4) : conj (sub a b)=sub (conj a) (conj b) := by
  apply extCoordinates <;> simp [conj,sub,add,neg] <;> ring

theorem conjugateScale (t : ℝ) (a : Q4) : conj (scale t a)=scale t (conj a) := by
  apply extCoordinates <;> simp [conj,scale]

theorem conjugateReal (t : ℝ) : conj (realQ t)=realQ t := by
  apply extCoordinates <;> simp [conj,realQ,scale,one]

theorem realAdd (a b : ℝ) : add (realQ a) (realQ b)=realQ (a+b) := by
  apply extCoordinates <;> simp [add,realQ,scale,one]

theorem realSub (a b : ℝ) : sub (realQ a) (realQ b)=realQ (a-b) := by
  apply extCoordinates <;> simp [sub,add,neg,realQ,scale,one,sub_eq_add_neg]

theorem realMul (a b : ℝ) : mul (realQ a) (realQ b)=realQ (a*b) := by
  apply extCoordinates <;> simp [mul,realQ,scale,one]

theorem conjSum (q : Q4) : add q (conj q)=realQ (2*q.r) := by
  apply extCoordinates <;> simp [add,conj,realQ,scale,one]; ring

theorem normPositiveOfRealPositive (q : Q4) (hq : 0<q.r) : 0<sqNorm q := by
  unfold sqNorm ip
  have h : 0<q.r*q.r := mul_pos hq hq
  nlinarith [sq_nonneg q.i,sq_nonneg q.j,sq_nonneg q.k]

/-- Unit phase of the one-line turn. -/
def turnPhase (B : Q4) : Q4 := mul (neg (conj B)) (inv B)

theorem turnPhaseUnit (B : Q4) (hB : sqNorm B≠0) :
    sqNorm (turnPhase B)=1 := by
  unfold turnPhase
  rw [sqNormMul,sqNormNeg,sqNormConj,sqNormInv B hB,mul_inv_cancel₀ hB]

theorem turnPhaseDifference (B : Q4) (hB : sqNorm B≠0) :
    mul (sub (turnPhase B) one) B=realQ (-2*B.r) := by
  unfold turnPhase
  rw [mulSubLeft,oneMul,mulAssoc,invMul B hB,mulOne]
  apply extCoordinates <;> simp [sub,add,neg,conj,realQ,scale,one]; ring

end Q4

theorem qHermSubLeft {k : ℕ} (a b c : QVec k) :
    qHerm (qVecSub a b) c=Q4.sub (qHerm a c) (qHerm b c) := by
  calc
    _=Q4.conj (qHerm c (qVecSub a b)) := (qHermConj _ _).symm
    _=Q4.conj (Q4.sub (qHerm c a) (qHerm c b)) := by rw [qHermSubRight]
    _=_ := by rw [Q4.conjSub,qHermConj,qHermConj]

theorem qVectorScaleAsRight {k : ℕ} (x : QVec k) (t : ℝ) :
    qVecScale t x=qRight x (Q4.realQ t) := by
  funext i
  exact (Q4.realMultiplyRight t (x i)).symm

theorem qHermScaleLeft {k : ℕ} (x y : QVec k) (t : ℝ) :
    qHerm (qVecScale t x) y=Q4.scale t (qHerm x y) := by
  rw [qVectorScaleAsRight,qHermLeftScalar,Q4.conjugateReal,Q4.realMultiplyLeft]

theorem qHermScaleRight {k : ℕ} (x y : QVec k) (t : ℝ) :
    qHerm x (qVecScale t y)=Q4.scale t (qHerm x y) := by
  rw [qVectorScaleAsRight,qHermRightScalar,Q4.realMultiplyRight]

theorem qHermSelfReal {k : ℕ} (z : QVec k) :
    qHerm z z=Q4.realQ (∑ i, Q4.sqNorm (z i)) := by
  unfold qHerm
  simp only [Q4.conjMulSelf]
  apply Q4.extCoordinates <;> simp [qSum,Q4.realQ,Q4.scale,Q4.one]

/-- The squared norm of the real representation equals the real
component of the Hermitian pairing. -/
theorem qNormAsRealDot {k : ℕ} (x : QVec k) :
    (qHerm x x).r=dot (toReal x) (toReal x) :=
  (realHermitianDot x x).symm

theorem qNormPosOfNonzero {k : ℕ} (x : QVec k)
    (hn : toReal x≠0) : 0<(qHerm x x).r := by
  rw [qNormAsRealDot]
  have h0 := roundDotSelfNonneg (toReal x)
  by_contra! h
  exact hn (roundDotSelfZero _ (le_antisymm h h0))

theorem qVecSubNonzero {k : ℕ} (e f : QVec k) (hne : e≠f) :
    toReal (qVecSub e f)≠0 := by
  intro h
  apply hne
  funext i
  apply Q4.extCoordinates
  · have h' := congrArg (fun x : Vec (QIndex k) => x (i,0)) h
    simp [toReal,qVecSub,Q4.sub,Q4.add,Q4.neg] at h'
    linarith
  · have h' := congrArg (fun x : Vec (QIndex k) => x (i,1)) h
    simp [toReal,qVecSub,Q4.sub,Q4.add,Q4.neg] at h'
    linarith
  · have h' := congrArg (fun x : Vec (QIndex k) => x (i,2)) h
    simp [toReal,qVecSub,Q4.sub,Q4.add,Q4.neg] at h'
    linarith
  · have h' := congrArg (fun x : Vec (QIndex k) => x (i,3)) h
    simp [toReal,qVecSub,Q4.sub,Q4.add,Q4.neg] at h'
    linarith

/-- ||e-f||²=2 Re <e-f,e> for two unit vectors. -/
theorem differenceNormIdentity {k : ℕ} (e f : QVec k)
    (he : qHerm e e=Q4.one) (hf : qHerm f f=Q4.one) :
    qHerm (qVecSub e f) (qVecSub e f)=
      Q4.realQ (2*(qHerm (qVecSub e f) e).r) := by
  simp only [qHermSubLeft,qHermSubRight,he,hf]
  have hconj := qHermConj f e
  rw [← hconj]
  apply Q4.extCoordinates <;> simp [Q4.realQ,Q4.sub,Q4.add,Q4.neg,Q4.conj,Q4.scale,Q4.one]; ring

/-- The normalized difference line is Hermitian unit. -/
theorem normalizedDifferenceUnit {k : ℕ} (e f : QVec k) (r : ℝ)
    (he : qHerm e e=Q4.one) (hf : qHerm f f=Q4.one)
    (hr : r≠0) (hr2 : r^2=2*(qHerm (qVecSub e f) e).r) :
    qHerm (qVecScale r⁻¹ (qVecSub e f)) (qVecScale r⁻¹ (qVecSub e f))=Q4.one := by
  rw [qHermScaleLeft,qHermScaleRight,Q4.scaleScale, differenceNormIdentity e f he hf]
  rw [← hr2]
  unfold Q4.realQ
  rw [Q4.scaleScale]
  have h : r⁻¹*r⁻¹*r^2=1 := by field_simp [hr]
  rw [h,Q4.scaleOne]

/-- Actual one-line turn maps e to f; all factors are explicit.
This is not a finite sample: it is the algebraic rank-one construction. -/
theorem normalizedDifferenceTurn {k : ℕ} (e f : QVec k) (r : ℝ)
    (hr : r≠0) (hr2 : r^2=2*(qHerm (qVecSub e f) e).r)
    (hB : Q4.sqNorm (qHerm (qVecSub e f) e)≠0) :
    qLineTurn (qVecScale r⁻¹ (qVecSub e f))
      (Q4.turnPhase (qHerm (qVecSub e f) e)) e=f := by
  let B:=qHerm (qVecSub e f) e
  let g:=qVecScale r⁻¹ (qVecSub e f)
  have hpair : qHerm g e=Q4.scale r⁻¹ B := by
    exact qHermScaleLeft _ _ _
  have hphase : Q4.mul (Q4.sub (Q4.turnPhase B) Q4.one) (qHerm g e)=Q4.realQ (-r) := by
    rw [hpair,Q4.mulScaleRight,Q4.turnPhaseDifference B hB]
    unfold Q4.realQ
    rw [Q4.scaleScale]
    have h : r⁻¹*(-2*B.r)= -r := by
      have h2 : r^2=2*B.r := hr2
      rw [neg_mul,← h2]
      field_simp [hr]
    rw [h]
  have hact := lineTurnMatrixAction g e (Q4.turnPhase B)
  rw [← hact]
  -- Use the explicit matrix action expansion already proved for line turns.
  funext i
  have heq : qAct (lineTurnMatrix g (Q4.turnPhase B)) e i =
      Q4.add (e i) (Q4.mul (g i)
        (Q4.mul (Q4.sub (Q4.turnPhase B) Q4.one) (qHerm g e))) := by
    -- Recover the rank-one form from the decomposition form, without
    -- asserting any additional unitary property.
    rw [lineTurnMatrixAction]
    change Q4.add (Q4.sub (e i) (Q4.mul (g i) (qHerm g e)))
      (Q4.mul (g i) (Q4.mul (Q4.turnPhase B) (qHerm g e)))=_
    rw [Q4.addSubAdd,← Q4.mulSubRight,Q4.mulSubLeft,Q4.oneMul]
  rw [heq,hphase,Q4.realMultiplyRight]
  change Q4.add (e i) (Q4.scale (-r) (Q4.scale r⁻¹ (Q4.sub (e i) (f i))))=f i
  rw [Q4.scaleScale]
  have h : (-r)*r⁻¹= -1 := by field_simp [hr]
  rw [h]
  apply Q4.extCoordinates <;> simp [Q4.add,Q4.scale,Q4.sub,Q4.neg]

/-- Same Hermitian x-coefficient makes the difference line orthogonal to x. -/
theorem normalizedDifferenceOrthogonal {k : ℕ} (x e f : QVec k) (r : ℝ)
    (h : qHerm x e=qHerm x f) :
    qHerm (qVecScale r⁻¹ (qVecSub e f)) x=Q4.zero := by
  rw [qHermScaleLeft,qHermSubLeft]
  have h' : qHerm e x=qHerm f x := by
    rw [← qHermConj x e,← qHermConj x f,h]
  rw [h',Q4.subSelf]
  apply Q4.extCoordinates <;> simp [Q4.scale,Q4.zero]

/-- Constructive isotropy orbit result in quaternionic coordinates. -/
theorem sameCoefficientUnitary {k : ℕ} (x e f : QVec k)
    (he : qHerm e e=Q4.one) (hf : qHerm f f=Q4.one)
    (hcoeff : qHerm x e=qHerm x f) :
    ∃ A : QMat k, IsSp A ∧ qAct A x=x ∧ qAct A e=f := by
  by_cases h : e=f
  · subst f
    -- Identity is obtained by turning the unit e-line by one.
    refine ⟨lineTurnMatrix e Q4.one, lineTurnMatrixIsSp _ _ he (by norm_num [Q4.sqNorm,Q4.ip,Q4.one]), ?_, ?_⟩
    · rw [lineTurnMatrixAction]
      funext i
      change Q4.add (Q4.sub (x i) (Q4.mul (e i) (qHerm e x)))
         (Q4.mul (e i) (Q4.mul Q4.one (qHerm e x)))=x i
      rw [Q4.oneMul,Q4.addNegCancel]
    · rw [lineTurnMatrixAction]
      have he1 := qLineTurnOnLine e Q4.one Q4.one he
      simp only [Q4.oneMul] at he1
      have hr : qRight e Q4.one=e := funext (fun i => Q4.mulOne (e i))
      rwa [hr] at he1
  · let B:=qHerm (qVecSub e f) e
    have hpos : 0< (qHerm (qVecSub e f) (qVecSub e f)).r :=
      qNormPosOfNonzero _ (qVecSubNonzero e f h)
    rw [differenceNormIdentity e f he hf] at hpos
    have hBreal : 0<B.r := by
      change 0<(Q4.realQ (2*B.r)).r at hpos
      simp [Q4.realQ,Q4.scale,Q4.one] at hpos
      linarith
    have hB : Q4.sqNorm B≠0 := ne_of_gt (Q4.normPositiveOfRealPositive B hBreal)
    let r:=Real.sqrt (2*B.r)
    have hrp : 0<r := Real.sqrt_pos.2 (by linarith)
    have hr : r≠0 := ne_of_gt hrp
    have hr2 : r^2=2*B.r := Real.sq_sqrt (by linarith)
    let g:=qVecScale r⁻¹ (qVecSub e f)
    have hg : qHerm g g=Q4.one := normalizedDifferenceUnit e f r he hf hr hr2
    have ha : Q4.sqNorm (Q4.turnPhase B)=1 := Q4.turnPhaseUnit B hB
    refine ⟨lineTurnMatrix g (Q4.turnPhase B),lineTurnMatrixIsSp _ _ hg ha,?_,?_⟩
    · rw [lineTurnMatrixAction]
      exact qLineTurnFixesPerp g x _ (normalizedDifferenceOrthogonal x e f r hcoeff)
    · rw [lineTurnMatrixAction]
      exact normalizedDifferenceTurn e f r hr hr2 hB

theorem qHermUnitFromSphere {k : ℕ} (x : Vec (QIndex k))
    (hx : dot x x=1) : qHerm (fromReal x) (fromReal x)=Q4.one := by
  have h := qHermSelfReal (fromReal x)
  have hr : (qHerm (fromReal x) (fromReal x)).r=1 := by
    rw [qNormAsRealDot,realQuaternionRoundTrip]
    exact hx
  rw [h] at hr
  simp [Q4.realQ,Q4.scale,Q4.one] at hr
  rw [h,hr]
  exact Q4.scaleOne _

/-- The standard quaternionic isotropy orbit theorem, with an explicit
rank-one quaternionic unitary constructed in sameCoefficientUnitary. -/
theorem spIsotropyTransitive : SpIsotropyTransitiveGoal := by
  intro k _hk x n m _hx _hn _hm hnn hmm hcoeff
  obtain ⟨A,hA,hAx,hAn⟩ :=
    sameCoefficientUnitary (fromReal x) (fromReal n) (fromReal m)
      (qHermUnitFromSphere n hnn) (qHermUnitFromSphere m hmm) hcoeff
  refine ⟨A,hA,?_,?_⟩
  · unfold spAct
    rw [hAx,realQuaternionRoundTrip]
  · unfold spAct
    rw [hAn,realQuaternionRoundTrip]

/-- Support depends only on the vertical quaternion and round unit
length, proven from actual invariance and the rank-one isotropy turn. -/
theorem supportSameVertical {k : ℕ} (hk : 2≤k)
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (x n m : Vec (QIndex k)) (hx : OnSphere x)
    (hn : Tangent x n) (hm : Tangent x m)
    (hnn : dot n n=1) (hmm : dot m m=1)
    (hcoeff : qHerm (fromReal x) (fromReal n)=qHerm (fromReal x) (fromReal m)) :
    support F.F x n=support F.F x m := by
  obtain ⟨A,hA,hAx,hAn⟩ := spIsotropyTransitive k hk x n m hx hn hm hnn hmm hcoeff
  have hs := actualSpSupportInvariant F hF A hA x n hx
  rw [hAx,hAn] at hs
  exact hs.symm

theorem qHermZeroLeft {k : ℕ} (x : QVec k) :
    qHerm (fun _ => Q4.zero) x=Q4.zero := by
  unfold qHerm
  simp only [Q4.conjZero,Q4.zeroMul]
  apply Q4.extCoordinates <;> simp [qSum,Q4.zero]

/-- Actual transitivity of the standard Sp(k) action on the round
sphere (not a new axiom in the metric data). -/
theorem spRoundTransitive {k : ℕ} (x y : Vec (QIndex k))
    (hx : OnSphere x) (hy : OnSphere y) :
    ∃ A : QMat k, IsSp A ∧ spAct A x=y := by
  have hc : qHerm (fun _ : Fin k => Q4.zero) (fromReal x)=
      qHerm (fun _ : Fin k => Q4.zero) (fromReal y) := by
    rw [qHermZeroLeft,qHermZeroLeft]
  obtain ⟨A,hA,_hf,hAxy⟩ :=
    sameCoefficientUnitary (fun _ : Fin k => Q4.zero) (fromReal x) (fromReal y)
      (qHermUnitFromSphere x hx) (qHermUnitFromSphere y hy) hc
  exact ⟨A,hA,by unfold spAct; rw [hAxy,realQuaternionRoundTrip]⟩

/-- The transitive quaternionic linear action gives actual Finsler
isometries, represented by smooth linear extensions and their inverses. -/
theorem spInvariantHomogeneous {k : ℕ} (F : SphereMetric (QIndex k))
    (hF : SpInvariant F) : Homogeneous F := by
  intro x y hx hy
  obtain ⟨A,hA,hAxy⟩ := spRoundTransitive x y hx hy
  let L := spLinear A
  let E : Vec (QIndex k) ≃ₗ[ℝ] Vec (QIndex k) :=
    LinearEquiv.ofBijective L ⟨spActInjective A hA,spActionSurjective A hA⟩
  let C := E.toContinuousLinearEquiv
  let D : SphereDiffeomorphism (QIndex k) :=
    { f := C
      inv := C.symm
      smoothF := C.toContinuousLinearMap.contDiff
      smoothInv := C.symm.toContinuousLinearMap.contDiff
      intoSphere := fun z hz => spActPreservesSphere A hA z hz
      invIntoSphere := by
        intro z hz
        change dot (C.symm z) (C.symm z)=1
        have hh := spActPreservesDot A hA (C.symm z) (C.symm z)
        change dot (C (C.symm z)) (C (C.symm z))=dot (C.symm z) (C.symm z) at hh
        rw [C.apply_symm_apply] at hh
        exact hh.symm.trans hz
      leftInverse := fun z _ => C.symm_apply_apply z
      rightInverse := fun z _ => C.apply_symm_apply z }
  refine ⟨D,?_,hAxy⟩
  intro z v hz hv
  change F.F (C z) ((fderiv ℝ C.toContinuousLinearMap z) v)=F.F z v
  rw [ContinuousLinearMap.fderiv]
  exact hF A hA z v hz hv


end
end HomogeneousRanders
