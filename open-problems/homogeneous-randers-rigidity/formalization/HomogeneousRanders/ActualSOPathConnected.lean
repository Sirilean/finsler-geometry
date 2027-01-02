import HomogeneousRanders.ActualSOReflectionReduction
import HomogeneousRanders.SphereSimplyConnectedTopological
import HomogeneousRanders.ActualContactRadialChart
import Mathlib.Data.List.Induction

/-! A product of two actual real reflections lies on a path from
identity: continuously move one normalized normal to the other.
Pair the even correction list and multiply the paths. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Topology
open scoped BigOperators unitInterval

def actualSOMatrixSet (m : ℕ) : Set (Matrix (Fin m) (Fin m) ℝ) :=
  {A|RealPairingMatrix A ∧ A.det=1}

theorem actualReflectionScaleInvariant {m : ℕ} (a : Vec (Fin m)) (ha : a≠0)
    (r : ℝ) (hr : r≠0) :
    actualRealReflectionMatrix (r • a)=actualRealReflectionMatrix a := by
  ext i j
  unfold actualRealReflectionMatrix
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.replicateCol_apply,Matrix.replicateRow_apply,
    Fintype.sum_unique,Pi.smul_apply,smul_eq_mul,dotSmulLeft,dotSmulRight]
  field_simp [hr,(roundDotSelfPositive a ha).ne']

theorem actualReflectionInvolution {m : ℕ} (a : Vec (Fin m)) (ha : a≠0) :
    actualRealReflectionMatrix a*actualRealReflectionMatrix a=1 := by
  ext i j
  have h := congrFun (reflectRoundInvolution a (localBasis j) ha) i
  rw [←actualRealReflectionMatrix_action,←actualRealReflectionMatrix_action,
    Matrix.mulVec_mulVec] at h
  simpa [Matrix.mulVec,localBasis,Matrix.one_apply,dotProduct,mul_ite] using h

theorem actualReflectionPairPath {n : ℕ} (hn : 2≤n)
    (a b : Vec (Fin (n+1))) (ha : a≠0) (hb : b≠0) :
    ∃ P : unitInterval→Matrix (Fin (n+1)) (Fin (n+1)) ℝ,
      Continuous P ∧ P 0=1 ∧ P 1=actualRealReflectionMatrix a*actualRealReflectionMatrix b ∧
        ∀ t,P t∈actualSOMatrixSet (n+1) := by
  let a₀ : RoundSphereType n := ⟨contactRoundDirection a,contactRoundDirectionUnit a ha⟩
  let b₀ : RoundSphereType n := ⟨contactRoundDirection b,contactRoundDirectionUnit b hb⟩
  letI := sphereCoordinatePathConnected n hn
  let p : Path b₀ a₀ := (PathConnectedSpace.joined b₀ a₀).somePath
  let P := fun t=>actualRealReflectionMatrix (p t).val*actualRealReflectionMatrix b
  have hnorm : ∀ t,(p t).val≠0 := by
    intro t h
    have he := (p t).property
    rw [h] at he
    simp [OnSphere,dot] at he
  have hp : Continuous (fun t=>(p t).val) := continuous_subtype_val.comp p.continuous
  have hP : Continuous P := by
    apply Continuous.mul _ continuous_const
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    unfold actualRealReflectionMatrix
    simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.replicateCol_apply,Matrix.replicateRow_apply,
      Fintype.sum_unique]
    apply continuous_const.add
    apply Continuous.mul
    · exact ((continuous_const.div (selfDotContinuous.comp hp)
        (fun t=>(roundDotSelfPositive _ (hnorm t)).ne')).mul (continuous_apply i |>.comp hp))
    · exact (continuous_apply j).comp hp
  refine ⟨P,hP,?_,?_,?_⟩
  · change actualRealReflectionMatrix (p 0).val*actualRealReflectionMatrix b=1
    rw [p.source]
    unfold b₀ contactRoundDirection
    rw [actualReflectionScaleInvariant b hb _ (inv_ne_zero (roundLengthPositive b hb).ne'),
      actualReflectionInvolution b hb]
  · change actualRealReflectionMatrix (p 1).val*actualRealReflectionMatrix b=_
    rw [p.target]
    unfold a₀ contactRoundDirection
    rw [actualReflectionScaleInvariant a ha _ (inv_ne_zero (roundLengthPositive a ha).ne')]
  · intro t
    exact ⟨realPairingMatrix_mul (realPairingMatrix_reflection _ (hnorm t))
      (realPairingMatrix_reflection _ hb),by rw [show P t=actualRealReflectionMatrix (p t).val*actualRealReflectionMatrix b from rfl,
        Matrix.det_mul,actualRealReflectionMatrix_det _ (hnorm t),actualRealReflectionMatrix_det _ hb];norm_num⟩

theorem actualEvenReflectionProductPath {n : ℕ} (hn : 2≤n)
    (l : List (Vec (Fin (n+1)))) (hl : ∀ a∈l,a≠0) (he : Even l.length) :
    ∃ P : unitInterval→Matrix (Fin (n+1)) (Fin (n+1)) ℝ,
      Continuous P ∧ P 0=1 ∧ P 1=actualReflectionProduct l ∧
        ∀ t,P t∈actualSOMatrixSet (n+1) := by
  induction l using List.twoStepInduction with
  | nil => exact ⟨fun _=>1,continuous_const,rfl,rfl,fun _=>⟨realPairingMatrix_one,by simp⟩⟩
  | singleton a => simp at he
  | cons_cons a b l ih _ =>
    have hl' : ∀ c∈l,c≠0 := fun c hc=>hl c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
    have he' : Even l.length := by
      rw [List.length_cons,List.length_cons] at he
      have h := Nat.even_iff.mp he
      exact Nat.even_iff.mpr (by omega)
    obtain ⟨P,hP,hP0,hP1,hPS⟩ := actualReflectionPairPath hn a b
      (hl a (List.mem_cons_self)) (hl b (List.mem_cons_of_mem _ (List.mem_cons_self)))
    obtain ⟨Q,hQ,hQ0,hQ1,hQS⟩ := ih hl' he'
    refine ⟨fun t=>P t*Q t,hP.mul hQ,by dsimp only;rw [hP0,hQ0,mul_one],?_,?_⟩
    · dsimp only;rw [hP1,hQ1]
      exact (mul_assoc _ _ _)
    · intro t
      change P t * Q t ∈ actualSOMatrixSet (n+1)
      exact ⟨realPairingMatrix_mul (hPS t).1 (hQS t).1,
        by rw [Matrix.det_mul,(hPS t).2,(hQS t).2,one_mul]⟩

theorem actualSOMatrixPathConnected {n : ℕ} (hn : 2≤n) :
    IsPathConnected (actualSOMatrixSet (n+1)) := by
  have h1 : (1:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)∈actualSOMatrixSet (n+1) :=
    ⟨realPairingMatrix_one,by simp⟩
  have hPath (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (hA : A∈actualSOMatrixSet (n+1)) :
      JoinedIn (actualSOMatrixSet (n+1)) A 1 := by
    obtain ⟨l,hl,he,h⟩ := actualSOEvenReflectionCorrection A hA.1 hA.2
    obtain ⟨P,hP,hP0,hP1,hPS⟩ := actualEvenReflectionProductPath hn l hl he
    refine ⟨⟨⟨fun t=>P t*A,hP.mul continuous_const⟩,by dsimp only;rw [hP0,one_mul],by dsimp only;rw [hP1,h]⟩,?_⟩
    intro t
    change P t * A ∈ actualSOMatrixSet (n+1)
    exact ⟨realPairingMatrix_mul (hPS t).1 hA.1,by rw [Matrix.det_mul,(hPS t).2,hA.2,one_mul]⟩
  exact ⟨1,h1,fun _ hA => (hPath _ hA).symm⟩

end
end HomogeneousRanders
