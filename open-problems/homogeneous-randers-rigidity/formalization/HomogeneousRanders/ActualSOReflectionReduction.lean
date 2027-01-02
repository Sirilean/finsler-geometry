import HomogeneousRanders.ActualQuaternionicStrictIsometry
import HomogeneousRanders.ActualSphereActionSO

/-! Constructive finite reflection reduction for every actual
orthogonal matrix. Correct one basis vector at a time by its
difference reflection, preserving all already corrected vectors;
the final correction product is literal identity on every column. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set
open scoped BigOperators

def actualReflectionProduct {m : ℕ} (l : List (Vec (Fin m))) : Matrix (Fin m) (Fin m) ℝ :=
  (l.map actualRealReflectionMatrix).prod

theorem actualReflectionProductOrthogonal {m : ℕ} (l : List (Vec (Fin m)))
    (hl : ∀ a∈l,a≠0) : RealPairingMatrix (actualReflectionProduct l) := by
  induction l with
  | nil => exact realPairingMatrix_one
  | cons a l ih =>
    exact realPairingMatrix_mul (realPairingMatrix_reflection a (hl a List.mem_cons_self))
      (ih (fun b hb=>hl b (List.mem_cons_of_mem _ hb)))

theorem actualReflectionProductDet {m : ℕ} (l : List (Vec (Fin m)))
    (hl : ∀ a∈l,a≠0) :
    (actualReflectionProduct l).det=(-1:ℝ)^l.length := by
  induction l with
  | nil => simp [actualReflectionProduct]
  | cons a l ih =>
    change (actualRealReflectionMatrix a*actualReflectionProduct l).det=(-1:ℝ)^(l.length+1)
    rw [Matrix.det_mul,actualRealReflectionMatrix_det a (hl a List.mem_cons_self),
      ih (fun b hb=>hl b (List.mem_cons_of_mem _ hb)),pow_succ']

theorem actualReflectionCorrectBasis {m : ℕ} (S : Finset (Fin m))
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : RealPairingMatrix A) :
    ∃ l : List (Vec (Fin m)),(∀ a∈l,a≠0) ∧
      ∀ i∈S,(actualReflectionProduct l*A).mulVec (localBasis i)=localBasis i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp⟩
  | insert i S hi ih =>
    obtain ⟨l,hl,hL⟩ := ih
    let B := actualReflectionProduct l*A
    have hB := realPairingMatrix_mul (actualReflectionProductOrthogonal l hl) hA
    let e := localBasis i
    let u := B.mulVec e
    by_cases h : u=e
    · refine ⟨l,hl,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact h
      · exact hL j hj
    · let a := u-e
      have ha : a≠0 := sub_ne_zero.mpr h
      have he : OnSphere e := by simp [e,OnSphere,localBasis,dot]
      have hu : OnSphere u := by change dot (B.mulVec e) (B.mulVec e)=1;rw [hB.2];exact he
      refine ⟨a::l,?_,?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl|hb
        · exact ha
        · exact hl b hb
      · intro j hj
        change ((actualRealReflectionMatrix a*actualReflectionProduct l)*A).mulVec (localBasis j)=_
        rw [mul_assoc,←Matrix.mulVec_mulVec,actualRealReflectionMatrix_action]
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact reflectRoundMapSpherePair u e hu he h
        · rw [hL j hj]
          have horth : dot a (localBasis j)=0 := by
            change dot (B.mulVec e-e) (localBasis j)=0
            have hdot : dot (B.mulVec e) (localBasis j)=dot e (localBasis j) := by
              conv_lhs => rw [←hL j hj]
              exact hB.2 e (localBasis j)
            rw [dotSubLeft,hdot,sub_self]
          simp [reflectRound,horth]

theorem actualOrthogonalReflectionCorrection {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : RealPairingMatrix A) :
    ∃ l : List (Vec (Fin m)),(∀ a∈l,a≠0) ∧ actualReflectionProduct l*A=1 := by
  obtain ⟨l,hl,h⟩ := actualReflectionCorrectBasis Finset.univ A hA
  refine ⟨l,hl,?_⟩
  ext i j
  have he := congrFun (h j (Finset.mem_univ j)) i
  simpa [Matrix.mulVec,localBasis,Matrix.one_apply,dotProduct,mul_ite] using he

theorem actualSOEvenReflectionCorrection {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : RealPairingMatrix A) (hdet : A.det=1) :
    ∃ l : List (Vec (Fin m)),(∀ a∈l,a≠0) ∧ Even l.length ∧ actualReflectionProduct l*A=1 := by
  obtain ⟨l,hl,h⟩ := actualOrthogonalReflectionCorrection A hA
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul,actualReflectionProductDet l hl,hdet,mul_one,Matrix.det_one] at hd
  exact ⟨l,hl,(neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℝ)≠1)).mp hd,h⟩

end
end HomogeneousRanders
