import HomogeneousRanders.SpAction

/-!
# Constructive rank-one quaternionic unitary rotations

The formula turns the quaternionic coefficient on a unit line by an
arbitrary unit quaternion and fixes the orthogonal complement.
These exact operations precede the full transitivity construction.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace Q4

theorem negZero : neg zero=zero := by
  apply extCoordinates <;> simp [neg,zero]

theorem addNegCancel (a b : Q4) :
    add (sub a b) b=a := by
  apply extCoordinates <;> simp [sub,add,neg]

theorem subSelf (a : Q4) : sub a a=zero := by
  apply extCoordinates <;> simp [sub,add,neg,zero]

theorem zeroAdd (a : Q4) : add zero a=a := by
  apply extCoordinates <;> simp [add,zero]

theorem addSubAdd (a b c : Q4) :
    add (sub a b) c=add a (sub c b) := by
  apply extCoordinates <;> simp [add,sub,neg] <;> ring

theorem mulSubRight (a b c : Q4) :
    mul a (sub b c)=sub (mul a b) (mul a c) := by
  apply extCoordinates <;> simp [mul,sub,add,neg] <;> ring

theorem mulSubLeft (a b c : Q4) :
    mul (sub a b) c=sub (mul a c) (mul b c) := by
  apply extCoordinates <;> simp [mul,sub,add,neg] <;> ring

theorem conjZero : conj zero=zero := by
  apply extCoordinates <;> simp [conj,zero]

end Q4

def qVecSub {k : ℕ} (x y : QVec k) : QVec k :=
  fun i => Q4.sub (x i) (y i)

def qRight {k : ℕ} (x : QVec k) (a : Q4) : QVec k :=
  fun i => Q4.mul (x i) a

theorem qSumSub {k : ℕ} (x y : QVec k) :
    qSum (qVecSub x y)=Q4.sub (qSum x) (qSum y) := by
  apply Q4.extCoordinates <;> simp [qSum,qVecSub,Q4.sub,Q4.add,Q4.neg,Finset.sum_add_distrib,Finset.sum_neg_distrib]

theorem qSumConj {k : ℕ} (x : QVec k) :
    Q4.conj (qSum x)=qSum (fun i => Q4.conj (x i)) := by
  apply Q4.extCoordinates <;> simp [qSum,Q4.conj,Finset.sum_neg_distrib]

theorem qSumMulRight {k : ℕ} (x : QVec k) (a : Q4) :
    qSum (qRight x a)=Q4.mul (qSum x) a := by
  apply Q4.extCoordinates <;>
    simp [qSum,qRight,Q4.mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_mul]

theorem qSumMulLeft {k : ℕ} (a : Q4) (x : QVec k) :
    qSum (fun i => Q4.mul a (x i))=Q4.mul a (qSum x) := by
  apply Q4.extCoordinates <;>
    simp [qSum,Q4.mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum]

theorem qHermConj {k : ℕ} (x y : QVec k) :
    Q4.conj (qHerm x y)=qHerm y x := by
  unfold qHerm
  rw [qSumConj]
  simp only [Q4.conjMul,Q4.conjConj]

theorem qHermAddRight {k : ℕ} (x y z : QVec k) :
    qHerm x (qVecAdd y z)=Q4.add (qHerm x y) (qHerm x z) := by
  unfold qHerm
  simp only [qVecAdd,Q4.mulAddRight]
  exact qSumAdd _ _

theorem qHermAddLeft {k : ℕ} (x y z : QVec k) :
    qHerm (qVecAdd x y) z=Q4.add (qHerm x z) (qHerm y z) := by
  calc
    _=Q4.conj (qHerm z (qVecAdd x y)) := (qHermConj _ _).symm
    _=Q4.conj (Q4.add (qHerm z x) (qHerm z y)) := by rw [qHermAddRight]
    _=_ := by rw [Q4.conjugateAdd,qHermConj,qHermConj]

theorem qHermSubRight {k : ℕ} (x y z : QVec k) :
    qHerm x (qVecSub y z)=Q4.sub (qHerm x y) (qHerm x z) := by
  unfold qHerm
  simp only [qVecSub,Q4.mulSubRight]
  exact qSumSub _ _

theorem qHermRightScalar {k : ℕ} (x y : QVec k) (a : Q4) :
    qHerm x (qRight y a)=Q4.mul (qHerm x y) a := by
  unfold qHerm
  simp only [qRight,← Q4.mulAssoc]
  exact qSumMulRight _ _

theorem qHermLeftScalar {k : ℕ} (x y : QVec k) (a : Q4) :
    qHerm (qRight x a) y=Q4.mul (Q4.conj a) (qHerm x y) := by
  calc
    _=Q4.conj (qHerm y (qRight x a)) := (qHermConj _ _).symm
    _=Q4.conj (Q4.mul (qHerm y x) a) := by rw [qHermRightScalar]
    _=_ := by rw [Q4.conjMul,qHermConj]

/-- Orthogonal projection remainder for the quaternionic line eH. -/
def qPerp {k : ℕ} (e z : QVec k) : QVec k :=
  qVecSub z (qRight e (qHerm e z))

theorem qPerpOrthogonal {k : ℕ} (e z : QVec k) (he : qHerm e e=Q4.one) :
    qHerm e (qPerp e z)=Q4.zero := by
  rw [qPerp,qHermSubRight,qHermRightScalar,he,Q4.oneMul,Q4.subSelf]

theorem qPerpOrthogonalReverse {k : ℕ} (e z : QVec k) (he : qHerm e e=Q4.one) :
    qHerm (qPerp e z) e=Q4.zero := by
  rw [← qHermConj e (qPerp e z),qPerpOrthogonal e z he,Q4.conjZero]

theorem qLineDecompose {k : ℕ} (e z : QVec k) :
    qVecAdd (qPerp e z) (qRight e (qHerm e z))=z := by
  funext i
  exact Q4.addNegCancel (z i) (Q4.mul (e i) (qHerm e z))

def qLineTurn {k : ℕ} (e : QVec k) (a : Q4) (z : QVec k) : QVec k :=
  qVecAdd (qPerp e z) (qRight e (Q4.mul a (qHerm e z)))


/-- Exact Hermitian Gram of two decomposed vectors. -/
theorem qDecomposedInner {k : ℕ} (e z w : QVec k) (u v : Q4)
    (he : qHerm e e=Q4.one) :
    qHerm (qVecAdd (qPerp e z) (qRight e u))
          (qVecAdd (qPerp e w) (qRight e v)) =
      Q4.add (qHerm (qPerp e z) (qPerp e w)) (Q4.mul (Q4.conj u) v) := by
  simp only [qHermAddLeft,qHermAddRight,qHermLeftScalar,qHermRightScalar]
  rw [qPerpOrthogonal e w he,qPerpOrthogonalReverse e z he,he]
  simp only [Q4.mulZero,Q4.mulOne,Q4.addZero,Q4.zeroAdd]

/-- The unit line transformation is exactly Hermitian-unitary. -/
theorem qLineTurnPreserves {k : ℕ} (e z w : QVec k) (a : Q4)
    (he : qHerm e e=Q4.one) (ha : Q4.sqNorm a=1) :
    qHerm (qLineTurn e a z) (qLineTurn e a w)=qHerm z w := by
  calc
    _=Q4.add (qHerm (qPerp e z) (qPerp e w))
      (Q4.mul (Q4.conj (Q4.mul a (qHerm e z))) (Q4.mul a (qHerm e w))) :=
        qDecomposedInner e z w _ _ he
    _=Q4.add (qHerm (qPerp e z) (qPerp e w))
            (Q4.mul (Q4.conj (qHerm e z)) (qHerm e w)) := by
      rw [Q4.unitCoefficientPreserves a (qHerm e z) (qHerm e w) ha]
    _=qHerm (qVecAdd (qPerp e z) (qRight e (qHerm e z)))
             (qVecAdd (qPerp e w) (qRight e (qHerm e w))) :=
      (qDecomposedInner e z w _ _ he).symm
    _=qHerm z w := by rw [qLineDecompose,qLineDecompose]

/-- The transformation fixes every vector orthogonal to e. -/
theorem qLineTurnFixesPerp {k : ℕ} (e z : QVec k) (a : Q4)
    (h : qHerm e z=Q4.zero) : qLineTurn e a z=z := by
  funext i
  change Q4.add (Q4.sub (z i) (Q4.mul (e i) (qHerm e z)))
    (Q4.mul (e i) (Q4.mul a (qHerm e z)))=z i
  rw [h,Q4.mulZero,Q4.mulZero,Q4.mulZero]
  apply Q4.extCoordinates <;> simp [Q4.add,Q4.sub,Q4.neg,Q4.zero]

/-- On the chosen unit line the coefficient is exactly multiplied by a. -/
theorem qLineTurnOnLine {k : ℕ} (e : QVec k) (a b : Q4)
    (he : qHerm e e=Q4.one) :
    qLineTurn e a (qRight e b)=qRight e (Q4.mul a b) := by
  funext i
  unfold qLineTurn qVecAdd qPerp qVecSub
  rw [qHermRightScalar,he,Q4.oneMul]
  simp only [qRight,Q4.subSelf,Q4.zeroAdd]

/-- Matrix of the rank-one turn. The next step is identifying its
action with qLineTurn and then using at most two such line turns
to map an arbitrary pair of equal-norm horizontal vectors. -/
def lineTurnMatrix {k : ℕ} (e : QVec k) (a : Q4) : QMat k :=
  fun i j => Q4.add (if i=j then Q4.one else Q4.zero)
    (Q4.mul (Q4.mul (e i) (Q4.sub a Q4.one)) (Q4.conj (e j)))


theorem qSumDiagonal {k : ℕ} (i : Fin k) (z : QVec k) :
    qSum (fun j => if i=j then z j else Q4.zero)=z i := by
  classical
  apply Q4.extCoordinates <;> simp [qSum,Q4.zero,apply_ite]

theorem lineTurnMatrixAction {k : ℕ} (e z : QVec k) (a : Q4) :
    qAct (lineTurnMatrix e a) z=qLineTurn e a z := by
  funext i
  have hd : (fun j => Q4.mul (if i=j then Q4.one else Q4.zero) (z j)) =
      (fun j => if i=j then z j else Q4.zero) := by
    funext j
    by_cases hij : i=j <;> simp [hij,Q4.oneMul,Q4.zeroMul]
  have hr : qSum (fun j => Q4.mul (Q4.mul (Q4.mul (e i)
        (Q4.sub a Q4.one)) (Q4.conj (e j))) (z j)) =
        Q4.mul (e i) (Q4.mul (Q4.sub a Q4.one) (qHerm e z)) := by
    calc
      _=qSum (fun j => Q4.mul (e i) (Q4.mul (Q4.sub a Q4.one)
           (Q4.mul (Q4.conj (e j)) (z j)))) := by simp only [Q4.mulAssoc]
      _=Q4.mul (e i) (qSum (fun j => Q4.mul (Q4.sub a Q4.one)
           (Q4.mul (Q4.conj (e j)) (z j)))) := qSumMulLeft _ _
      _=_ := by rw [qSumMulLeft]; rfl
  calc
    _=Q4.add (qSum (fun j => Q4.mul (if i=j then Q4.one else Q4.zero) (z j)))
       (qSum (fun j => Q4.mul (Q4.mul (Q4.mul (e i)
         (Q4.sub a Q4.one)) (Q4.conj (e j))) (z j))) := by
      unfold qAct lineTurnMatrix
      simp only [Q4.mulAddLeft]
      exact qSumAdd _ _
    _=Q4.add (z i) (Q4.mul (e i) (Q4.mul (Q4.sub a Q4.one) (qHerm e z))) := by
      rw [hd,qSumDiagonal,hr]
    _=Q4.add (Q4.sub (z i) (Q4.mul (e i) (qHerm e z)))
              (Q4.mul (e i) (Q4.mul a (qHerm e z))) := by
      rw [Q4.addSubAdd,← Q4.mulSubRight,Q4.mulSubLeft,Q4.oneMul]
    _=_ := rfl

theorem lineTurnMatrixIsSp {k : ℕ} (e : QVec k) (a : Q4)
    (he : qHerm e e=Q4.one) (ha : Q4.sqNorm a=1) :
    IsSp (lineTurnMatrix e a) := by
  intro z w
  rw [lineTurnMatrixAction,lineTurnMatrixAction]
  exact qLineTurnPreserves e z w a he ha

def LineTurnMatrixActionGoal : Prop :=
  ∀ k : ℕ, ∀ e z : QVec k, ∀ a : Q4,
    qAct (lineTurnMatrix e a) z=qLineTurn e a z

/-- A reflection/phase construction must prove this via the above
actual unitary transformations, not import isotropy transitivity as
a field of SpInvariant. -/
def TwoHorizontalUnitVectorsGoal : Prop :=
  ∀ k : ℕ, ∀ x e f : QVec k,
    qHerm x x=Q4.one → qHerm e e=Q4.one → qHerm f f=Q4.one →
    qHerm x e=Q4.zero → qHerm x f=Q4.zero →
    ∃ A : QMat k, IsSp A ∧ qAct A x=x ∧ qAct A e=f

end
end HomogeneousRanders
