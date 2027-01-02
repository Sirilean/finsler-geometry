import HomogeneousRanders.Goals
import HomogeneousRanders.Support

/-!
# The actual standard quaternionic action and invariant support

The action is the explicit four-coordinate quaternionic-linear matrix
action from Goals.lean. These lemmas are not a surrogate for
isotropy transitivity; they establish the algebra and support invariance
that precede the transitivity step.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace Q4

theorem mulAddRight (a b c : Q4) :
    mul a (add b c)=add (mul a b) (mul a c) := by
  apply extCoordinates <;> simp [mul,add] <;> ring

theorem mulAddLeft (a b c : Q4) :
    mul (add a b) c=add (mul a c) (mul b c) := by
  apply extCoordinates <;> simp [mul,add] <;> ring

theorem mulScaleRight (a b : Q4) (t : ℝ) :
    mul a (scale t b)=scale t (mul a b) := by
  apply extCoordinates <;> simp [mul,scale] <;> ring

theorem mulScaleLeft (a b : Q4) (t : ℝ) :
    mul (scale t a) b=scale t (mul a b) := by
  apply extCoordinates <;> simp [mul,scale] <;> ring

theorem addZero (a : Q4) : add a zero=a := by
  apply extCoordinates <;> simp [add,zero]

theorem mulZero (a : Q4) : mul a zero=zero := by
  apply extCoordinates <;> simp [mul,zero]

theorem zeroMul (a : Q4) : mul zero a=zero := by
  apply extCoordinates <;> simp [mul,zero]

theorem conjugateAdd (a b : Q4) : conj (add a b)=add (conj a) (conj b) := by
  apply extCoordinates <;> simp [conj,add] <;> ring

/-- A unit quaternion acting on a quaternionic coefficient preserves the
full quaternion-valued inner product, not merely its real part. -/
theorem unitCoefficientPreserves (a u v : Q4) (ha : sqNorm a=1) :
    mul (conj (mul a u)) (mul a v)=mul (conj u) v := by
  have hunit : mul (conj a) a=one := by
    rw [conjMulSelf,ha]
    apply extCoordinates <;> simp [scale,one]
  calc
    _=mul (mul (conj u) (conj a)) (mul a v) := by rw [conjMul]
    _=mul (conj u) (mul (conj a) (mul a v)) := by rw [mulAssoc]
    _=mul (conj u) (mul (mul (conj a) a) v) := by
      rw [mulAssoc]
    _=mul (conj u) v := by rw [hunit,oneMul]

end Q4

theorem realQuaternionRoundTrip {k : ℕ} (x : Vec (QIndex k)) :
    toReal (fromReal x)=x := by
  funext ij
  rcases ij with ⟨i,j⟩
  fin_cases j <;> simp [toReal,fromReal]

theorem quaternionRealRoundTrip {k : ℕ} (x : QVec k) :
    fromReal (toReal x)=x := by
  funext i
  apply Q4.extCoordinates <;> simp [fromReal,toReal]

/-- Real part of the quaternionic Hermitian pairing equals the explicit
Euclidean dot product of the real coordinates. -/
theorem realHermitianDot {k : ℕ} (x y : QVec k) :
    dot (toReal x) (toReal y)=(qHerm x y).r := by
  simp only [dot,qHerm,qSum,Q4.mul,Q4.conj]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Fin.sum_univ_succ,toReal]
  ring

theorem spActPreservesDot {k : ℕ} (A : QMat k) (hA : IsSp A)
    (x y : Vec (QIndex k)) :
    dot (spAct A x) (spAct A y)=dot x y := by
  calc
    _=(qHerm (qAct A (fromReal x)) (qAct A (fromReal y))).r :=
      realHermitianDot _ _
    _=(qHerm (fromReal x) (fromReal y)).r := by rw [hA]
    _=dot x y := by
      rw [← realHermitianDot,realQuaternionRoundTrip,realQuaternionRoundTrip]

theorem spActPreservesSphere {k : ℕ} (A : QMat k) (hA : IsSp A)
    (x : Vec (QIndex k)) (hx : OnSphere x) : OnSphere (spAct A x) := by
  unfold OnSphere at hx ⊢
  rw [spActPreservesDot A hA]
  exact hx

theorem spActPreservesTangent {k : ℕ} (A : QMat k) (hA : IsSp A)
    (x y : Vec (QIndex k)) (hy : Tangent x y) :
    Tangent (spAct A x) (spAct A y) := by
  unfold Tangent at hy ⊢
  rw [spActPreservesDot A hA]
  exact hy

theorem roundDotSelfNonneg {ι : Type*} [Fintype ι] (x : Vec ι) :
    0≤dot x x := by
  unfold dot
  exact Finset.sum_nonneg (fun i hi => mul_self_nonneg _)

theorem roundDotSelfZero {ι : Type*} [Fintype ι] (x : Vec ι)
    (h : dot x x=0) : x=0 := by
  classical
  funext i
  have hi : x i*x i≤dot x x := by
    unfold dot
    exact Finset.single_le_sum (fun j hj => mul_self_nonneg (x j)) (Finset.mem_univ i)
  have hz : x i*x i=0 := le_antisymm (h ▸ hi) (mul_self_nonneg _)
  exact (mul_eq_zero.mp hz).elim id id

/-- IsSp already entails injectivity just from the full pairing identity. -/
theorem spActInjective {k : ℕ} (A : QMat k) (hA : IsSp A) :
    Function.Injective (spAct A) := by
  intro x y hxy
  have hxx := spActPreservesDot A hA x x
  have hyy := spActPreservesDot A hA y y
  have hxy' := spActPreservesDot A hA x y
  rw [hxy] at hxx hxy'
  have hz : dot (x-y) (x-y)=0 := by
    simp only [dot,Pi.sub_apply,sub_mul,mul_sub,Finset.sum_sub_distrib]
    simp only [dot] at hxx hyy hxy'
    have hcomm : (∑ i, y i*x i)=(∑ i, x i*y i) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [hcomm]
    linarith
  exact sub_eq_zero.mp (roundDotSelfZero (x-y) hz)

/-- General support invariance under a genuine bijective real-pairing
isometry preserving the metric norm. The proof acts on the actual
unit-ball support set. No conclusion concerning mixed directions is
assumed. -/
theorem supportInvariantUnderPairingMap {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (U : Vec ι → Vec ι)
    (hsurj : Function.Surjective U)
    (hpair : ∀ x y, dot (U x) (U y)=dot x y)
    (hmetric : ∀ x y, OnSphere x → Tangent x y →
      F.F (U x) (U y)=F.F x y)
    (x p : Vec ι) (hx : OnSphere x) :
    support F.F (U x) (U p)=support F.F x p := by
  unfold support
  apply congrArg sSup
  ext r
  constructor
  · intro hr
    rcases hr with ⟨w,hw,hFw,hr⟩
    obtain ⟨z,rfl⟩ := hsurj w
    have hz : Tangent x z := by
      unfold Tangent at hw ⊢
      rwa [hpair] at hw
    refine ⟨z,hz,?_,?_⟩
    · rwa [hmetric x z hx hz] at hFw
    · rwa [hpair] at hr
  · intro hr
    rcases hr with ⟨z,hz,hFz,hr⟩
    refine ⟨U z,?_,?_,?_⟩
    · unfold Tangent at hz ⊢
      rwa [hpair]
    · rwa [hmetric x z hx hz]
    · rwa [hpair]

/-- Instantiation of the support invariance lemma with the exact Sp action.
Finite-dimensional surjectivity from the explicit action is tracked in
SpActionSurjectiveGoal, rather than asserted by a proof placeholder. -/
theorem spSupportInvariant {k : ℕ} (F : SphereMetric (QIndex k))
    (hF : SpInvariant F) (A : QMat k) (hA : IsSp A)
    (hsurj : Function.Surjective (spAct A))
    (x p : Vec (QIndex k)) (hx : OnSphere x) :
    support F.F (spAct A x) (spAct A p)=support F.F x p :=
  supportInvariantUnderPairingMap F (spAct A) hsurj
    (spActPreservesDot A hA) (hF A hA) x p hx


def qVecAdd {k : ℕ} (x y : QVec k) : QVec k :=
  fun i => Q4.add (x i) (y i)
def qVecScale {k : ℕ} (t : ℝ) (x : QVec k) : QVec k :=
  fun i => Q4.scale t (x i)

theorem qSumAdd {k : ℕ} (x y : QVec k) :
    qSum (qVecAdd x y)=Q4.add (qSum x) (qSum y) := by
  apply Q4.extCoordinates <;> simp [qSum,qVecAdd,Q4.add,Finset.sum_add_distrib]

theorem qSumScale {k : ℕ} (t : ℝ) (x : QVec k) :
    qSum (qVecScale t x)=Q4.scale t (qSum x) := by
  apply Q4.extCoordinates <;> simp [qSum,qVecScale,Q4.scale,Finset.mul_sum]

theorem fromRealAdd {k : ℕ} (x y : Vec (QIndex k)) :
    fromReal (x+y)=qVecAdd (fromReal x) (fromReal y) := by
  funext i
  apply Q4.extCoordinates <;> rfl

theorem fromRealScale {k : ℕ} (t : ℝ) (x : Vec (QIndex k)) :
    fromReal (t • x)=qVecScale t (fromReal x) := by
  funext i
  apply Q4.extCoordinates <;> rfl

theorem toRealAdd {k : ℕ} (x y : QVec k) :
    toReal (qVecAdd x y)=toReal x+toReal y := by
  funext ij
  rcases ij with ⟨i,j⟩
  fin_cases j <;> simp [toReal,qVecAdd,Q4.add]

theorem toRealScale {k : ℕ} (t : ℝ) (x : QVec k) :
    toReal (qVecScale t x)=t • toReal x := by
  funext ij
  rcases ij with ⟨i,j⟩
  fin_cases j <;> simp [toReal,qVecScale,Q4.scale]

theorem qActAdd {k : ℕ} (A : QMat k) (x y : QVec k) :
    qAct A (qVecAdd x y)=qVecAdd (qAct A x) (qAct A y) := by
  funext i
  change qSum (fun j => Q4.mul (A i j) (Q4.add (x j) (y j))) =
    Q4.add (qSum (fun j => Q4.mul (A i j) (x j))) (qSum (fun j => Q4.mul (A i j) (y j)))
  simp only [Q4.mulAddRight]
  exact qSumAdd _ _

theorem qActScale {k : ℕ} (A : QMat k) (t : ℝ) (x : QVec k) :
    qAct A (qVecScale t x)=qVecScale t (qAct A x) := by
  funext i
  change qSum (fun j => Q4.mul (A i j) (Q4.scale t (x j))) =
    Q4.scale t (qSum (fun j => Q4.mul (A i j) (x j)))
  simp only [Q4.mulScaleRight]
  exact qSumScale t _

/-- The explicitly defined quaternionic action is a real linear map. -/
def spLinear {k : ℕ} (A : QMat k) :
    Vec (QIndex k) →ₗ[ℝ] Vec (QIndex k) where
  toFun := spAct A
  map_add' x y := by
    unfold spAct
    rw [fromRealAdd,qActAdd,toRealAdd]
  map_smul' t x := by
    unfold spAct
    rw [fromRealScale,qActScale,toRealScale]
    rfl

theorem spActionSurjective {k : ℕ} (A : QMat k) (hA : IsSp A) :
    Function.Surjective (spAct A) := by
  have h : Function.Injective (spLinear A) := spActInjective A hA
  exact (LinearMap.injective_iff_surjective).mp h

theorem actualSpSupportInvariant {k : ℕ} (F : SphereMetric (QIndex k))
    (hF : SpInvariant F) (A : QMat k) (hA : IsSp A)
    (x p : Vec (QIndex k)) (hx : OnSphere x) :
    support F.F (spAct A x) (spAct A p)=support F.F x p :=
  spSupportInvariant F hF A hA (spActionSurjective A hA) x p hx

def SpActionSurjectiveGoal : Prop :=
  ∀ k : ℕ, ∀ A : QMat k, IsSp A → Function.Surjective (spAct A)

/-- The genuine isotropy orbit step: equal quaternionic vertical coordinate
and equal round unit length force a quaternionic unitary fixing x.
Not a field of SphereMetric or a premise of the main classification. -/
def SpIsotropyTransitiveGoal : Prop :=
  ∀ k : ℕ, 2≤k → ∀ x n m : Vec (QIndex k), OnSphere x →
    Tangent x n → Tangent x m → dot n n=1 → dot m m=1 →
    qHerm (fromReal x) (fromReal n)=qHerm (fromReal x) (fromReal m) →
    ∃ A : QMat k, IsSp A ∧ spAct A x=x ∧ spAct A n=m

end
end HomogeneousRanders
