import HomogeneousRanders.ActualSOPathConnected
import HomogeneousRanders.ActualComplexTransitive
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Every actual complex unitary matrix is joined to identity by
successive genuine unitary rank-one line phases. The finite basis
correction preserves all previously fixed columns; the phase path
is the exact exponential of a real angle. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Topology
open scoped BigOperators unitInterval

def actualUnitaryMatrixSet (l : ℕ) : Set (Matrix (Fin l) (Fin l) ℂ) :=
  {A|ComplexUnitaryMatrix A}

def actualComplexBasis {l : ℕ} (i : Fin l) : CVector l := fun j=>if i=j then 1 else 0

theorem actualComplexBasisHerm {l : ℕ} (i j : Fin l) :
    cHerm (actualComplexBasis i) (actualComplexBasis j)=(if i=j then 1 else 0) := by
  classical
  by_cases h:i=j
  · subst j
    simp [cHerm,actualComplexBasis]
  · simp [cHerm,actualComplexBasis,h]

theorem actualUnitaryOne {l : ℕ} : ComplexUnitaryMatrix (1 : Matrix (Fin l) (Fin l) ℂ) := by
  constructor
  · intro z;exact ⟨z,Matrix.one_mulVec z⟩
  · intro x y;rw [Matrix.one_mulVec,Matrix.one_mulVec]

theorem actualComplexLineMatrixOne {l : ℕ} (e : CVector l) :
    complexLineMatrix e 1=1 := by
  ext i j
  simp [complexLineMatrix,Matrix.mul_apply,Matrix.one_apply]

theorem actualComplexLinePhasePath {l : ℕ} (e : CVector l) (he : cHerm e e=1)
    (a : ℂ) (ha : ‖a‖=1) :
    ∃ P : unitInterval→Matrix (Fin l) (Fin l) ℂ,
      Continuous P ∧ P 0=1 ∧ P 1=complexLineMatrix e a ∧
        ∀ t,ComplexUnitaryMatrix (P t) := by
  obtain ⟨θ,hθ⟩ := (Complex.norm_eq_one_iff a).mp ha
  let u := fun t : unitInterval=>Complex.exp (((t.val*θ:ℝ):ℂ)*Complex.I)
  let P := fun t=>complexLineMatrix e (u t)
  have hu : Continuous u := by unfold u;fun_prop
  have hP : Continuous P := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    unfold P complexLineMatrix
    simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.replicateCol_apply,Matrix.replicateRow_apply,
      Fintype.sum_unique]
    fun_prop
  refine ⟨P,hP,?_,?_,?_⟩
  · simp [P,u,actualComplexLineMatrixOne]
  · simpa [P,u] using congrArg (complexLineMatrix e) hθ
  · intro t
    exact complexLineMatrix_unitary e he _ (Complex.norm_exp_ofReal_mul_I (t.val*θ))

theorem actualUnitaryCorrectBasisPath {l : ℕ} (S : Finset (Fin l))
    (A : Matrix (Fin l) (Fin l) ℂ) (hA : ComplexUnitaryMatrix A) :
    ∃ P : unitInterval→Matrix (Fin l) (Fin l) ℂ,
      Continuous P ∧ P 0=1 ∧ (∀ t,ComplexUnitaryMatrix (P t)) ∧
      ∀ i∈S,(P 1*A).mulVec (actualComplexBasis i)=actualComplexBasis i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _=>1,continuous_const,rfl,fun _=>actualUnitaryOne,by simp⟩
  | insert i S hi ih =>
    obtain ⟨P,hP,hP0,hPS,hFix⟩ := ih
    let B := P 1*A
    have hB := complexUnitary_comp _ _ (hPS 1) hA
    let x := B.mulVec (actualComplexBasis i)
    let y := actualComplexBasis i
    have hy : cHerm y y=1 := by simp [y,actualComplexBasisHerm]
    have hx : cHerm x x=1 := by unfold x;rw [hB.2];exact hy
    by_cases hh : x=y
    · refine ⟨P,hP,hP0,hPS,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hh
      · exact hFix j hj
    obtain ⟨e,a,he,ha,hxy,hOld⟩ := complex_unit_turn x y hx hy hh
    obtain ⟨Q,hQ,hQ0,hQ1,hQS⟩ := actualComplexLinePhasePath e he a ha
    refine ⟨fun t=>Q t*P t,hQ.mul hP,by dsimp only;rw [hQ0,hP0,mul_one],
      fun t=>complexUnitary_comp _ _ (hQS t) (hPS t),?_⟩
    intro j hj
    change ((Q 1*P 1)*A).mulVec (actualComplexBasis j)=_
    rw [mul_assoc,←Matrix.mulVec_mulVec,hQ1,complexLineMatrix_action]
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hxy
    · rw [hFix j hj]
      apply complexLineTurn_fix
      apply hOld
      change cHerm (actualComplexBasis j) (B.mulVec (actualComplexBasis i))=
        cHerm (actualComplexBasis j) (actualComplexBasis i)
      conv_lhs => rw [←hFix j hj]
      exact hB.2 _ _

theorem actualUnitaryMatrixPathConnected (l : ℕ) : IsPathConnected (actualUnitaryMatrixSet l) := by
  have hPath (A : Matrix (Fin l) (Fin l) ℂ) (hA : A∈actualUnitaryMatrixSet l) :
      JoinedIn (actualUnitaryMatrixSet l) A 1 := by
    obtain ⟨P,hP,hP0,hPS,hFix⟩ := actualUnitaryCorrectBasisPath Finset.univ A hA
    have hEnd : P 1*A=1 := by
      ext i j
      have he := congrFun (hFix j (Finset.mem_univ j)) i
      simpa [Matrix.mulVec,actualComplexBasis,Matrix.one_apply,dotProduct,mul_ite,eq_comm] using he
    refine ⟨⟨⟨fun t=>P t*A,hP.mul continuous_const⟩,by dsimp only;rw [hP0,one_mul],hEnd⟩,?_⟩
    intro t
    exact complexUnitary_comp _ _ (hPS t) hA
  exact ⟨1,actualUnitaryOne,fun _ hA => (hPath _ hA).symm⟩

end
end HomogeneousRanders
