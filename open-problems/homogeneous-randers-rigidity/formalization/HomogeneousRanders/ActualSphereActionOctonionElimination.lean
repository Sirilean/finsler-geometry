import HomogeneousRanders.ActualSphereActionOctonionRotations

/-! Actual finite coordinate elimination in the octonionic model.
The compensating two-plane rotations keep the real axis fixed and
preserve every previously cleared coordinate by the exact chosen
order. The second sequence also fixes the first imaginary axis. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped Matrix BigOperators

def octAxis (i:OIndex):Vec OIndex:=fun j=>if j=i then 1 else 0

def octRotApply (r:Fin 10) (c s:ℝ) (x:Vec OIndex):Vec OIndex:=
  fun k=>if k=octPlaneTable r 0 then c*x k-s*x (octPlaneTable r 1)
    else if k=octPlaneTable r 1 then s*x (octPlaneTable r 0)+c*x k
    else if k=octPlaneTable r 2 then c*x k-(octPlaneSign r:ℝ)*s*x (octPlaneTable r 3)
    else if k=octPlaneTable r 3 then (octPlaneSign r:ℝ)*s*x (octPlaneTable r 2)+c*x k
    else x k

private def octPartner (r : Fin 10) (k : OIndex) : OIndex :=
  if k=octPlaneTable r 0 then octPlaneTable r 1
  else if k=octPlaneTable r 1 then octPlaneTable r 0
  else if k=octPlaneTable r 2 then octPlaneTable r 3
  else if k=octPlaneTable r 3 then octPlaneTable r 2 else k

private def octWeight (r : Fin 10) (k : OIndex) : ℤ :=
  if k=octPlaneTable r 0 then -1
  else if k=octPlaneTable r 1 then 1
  else if k=octPlaneTable r 2 then -octPlaneSign r
  else if k=octPlaneTable r 3 then octPlaneSign r else 0

theorem octPlaneFacts : ∀ r : Fin 10, ∀ k : OIndex,
    octPartner r (octPartner r k)=k ∧
    octWeight r (octPartner r k) = -octWeight r k ∧
    (octWeight r k=0 ∨ (octWeight r k)^2=1) ∧
    (octPlaneSign r)^2=1 ∧
    octRotCoeff r 0 k k=1-(octWeight r k)^2 ∧
    octRotCoeff r 1 k k=(octWeight r k)^2 := by
  intro r
  fin_cases r <;> decide +kernel

theorem octOffDiagonal : ∀ r : Fin 10, ∀ k j : OIndex,
    octRotCoeff r 2 k j=(if j=octPartner r k then octWeight r k else 0) ∧
    octRotCoeff r 2 j k = -octRotCoeff r 2 k j := by
  intro r
  fin_cases r <;> decide +kernel

theorem octDiagonal : ∀ (r : Fin 10) (k j : OIndex),
    octRotCoeff r 0 k j=(if j=k then 1-(octWeight r k)^2 else 0) ∧
    octRotCoeff r 1 k j=(if j=k then (octWeight r k)^2 else 0) := by
  intro r k j
  by_cases hj : j=k
  · subst j
    simpa only [if_true] using (octPlaneFacts r k).2.2.2.2
  · rw [if_neg hj,if_neg hj]
    exact ⟨(octColumnSupport r 0 k j hj).2,(octColumnSupport r 1 k j hj).2⟩

theorem octTwoTerms (r : Fin 10) (c s : ℝ) (x : Vec OIndex) (k : OIndex) :
    (octRotation r c s).mulVec x k =
      (1-(octWeight r k:ℝ)^2+c*(octWeight r k:ℝ)^2)*x k +
        s*(octWeight r k:ℝ)*x (octPartner r k) := by
  change (∑ j,octRotation r c s k j*x j)=_
  unfold octRotation
  simp_rw [fun j => (octDiagonal r k j).1, fun j => (octDiagonal r k j).2,
    fun j => (octOffDiagonal r k j).1]
  simp [apply_ite Int.cast, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul]

theorem octBackwards (r : Fin 10) (c s : ℝ) (h : c^2+s^2=1) (x : Vec OIndex) :
    (octRotation r c (-s)).mulVec ((octRotation r c s).mulVec x)=x := by
  funext k
  obtain ⟨hm,hw,hb,_⟩ := octPlaneFacts r k
  rw [octTwoTerms,octTwoTerms,octTwoTerms,hm,hw,Int.cast_neg,neg_sq]
  rcases hb with hz|ho
  · simp [hz]
  · have he : (octWeight r k:ℝ)^2=1 := by exact_mod_cast ho
    rw [he]
    linear_combination x k*h + (s^2*x k)*he

theorem octTransposed (r : Fin 10) (c s : ℝ) :
    (octRotation r c s).transpose = octRotation r c (-s) := by
  have hs : ∀ r : Fin 10, ∀ k j : OIndex,
      octRotCoeff r 0 j k=octRotCoeff r 0 k j ∧ octRotCoeff r 1 j k=octRotCoeff r 1 k j := by
    intro t
    fin_cases t <;> decide +kernel
  ext i j
  rw [Matrix.transpose_apply]
  unfold octRotation
  rw [(hs r i j).1,(hs r i j).2,(octOffDiagonal r i j).2,Int.cast_neg]
  ring

theorem octFixedAxis (r : Fin 10) (c s : ℝ) (i : OIndex) (hi : octWeight r i=0) :
    (octRotation r c s).mulVec (octAxis i)=octAxis i := by
  funext k
  rw [octTwoTerms]
  have hz : octPartner r k = i → octWeight r k=0 := by
    intro he
    have h := (octPlaneFacts r k).2.1
    rw [he,hi] at h
    omega
  by_cases hk : k=i
  · subst k; simp [hi]
  · by_cases he : octPartner r k=i
    · simp [hz he]
    · simp [octAxis,hk,he]

theorem octRotation_apply (r:Fin 10) (c s:ℝ) (x:Vec OIndex):
    (octRotation r c s).mulVec x=octRotApply r c s x:=by
  funext k
  rw [octTwoTerms]
  have hs : (octPlaneSign r:ℝ)^2=1 := by exact_mod_cast (octPlaneFacts r k).2.2.2.1
  unfold octWeight octPartner octRotApply
  split_ifs <;> push_cast <;> ring_nf <;> simp [hs] <;> ring

theorem octRotation_dot (r:Fin 10) (c s:ℝ) (h:c^2+s^2=1) (x y:Vec OIndex):
    dot ((octRotation r c s).mulVec x) ((octRotation r c s).mulVec y)=dot x y:=by
  change ((octRotation r c s).mulVec x) ⬝ᵥ ((octRotation r c s).mulVec y) = x ⬝ᵥ y
  rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,octTransposed,octBackwards r c s h]

theorem octRotation_inverse (r:Fin 10) (c s:ℝ) (h:c^2+s^2=1) (x:Vec OIndex):
    (octRotation r c (-s)).mulVec ((octRotation r c s).mulVec x)=x:=by
  exact octBackwards r c s h x

def OctAutomorphism (A:Matrix OIndex OIndex ℝ):Prop:=
  RealPairingMatrix A ∧ A.mulVec (octAxis 0)=octAxis 0 ∧
  ∀ x y,A.mulVec (octMul x y)=octMul (A.mulVec x) (A.mulVec y)

theorem octRotation_fixes_real (r:Fin 10) (c s:ℝ):
    (octRotation r c s).mulVec (octAxis 0)=octAxis 0:=by
  exact octFixedAxis r c s 0 (by fin_cases r <;> decide +kernel)

theorem octRotation_fixes_first (r:Fin 10) (hr:6≤r.val) (c s:ℝ):
    (octRotation r c s).mulVec (octAxis 1)=octAxis 1:=by
  have h : ∀ t : Fin 10, 6 ≤ t.val → octWeight t 1=0 := by decide +kernel
  exact octFixedAxis r c s 1 (h r hr)

theorem octRotation_G2 (r:Fin 10) (c s:ℝ) (h:c^2+s^2=1):OctAutomorphism (octRotation r c s):=by
  refine ⟨⟨?_,octRotation_dot r c s h⟩,octRotation_fixes_real r c s,oct_rotation_automorphism r c s h⟩
  intro y
  exact ⟨(octRotation r c (-s)).mulVec y,by
    have h':c^2+(-s)^2=1:=by nlinarith
    simpa using octRotation_inverse r c (-s) h' y⟩

theorem oct_G2_one:OctAutomorphism (1:Matrix OIndex OIndex ℝ):=by
  refine ⟨realPairingMatrix_one,by simp,?_⟩
  intro x y;simp

theorem oct_G2_mul {A B:Matrix OIndex OIndex ℝ} (hA:OctAutomorphism A) (hB:OctAutomorphism B):OctAutomorphism (A*B):=by
  refine ⟨realPairingMatrix_mul hA.1 hB.1,?_,?_⟩
  · rw [←Matrix.mulVec_mulVec,hB.2.1,hA.2.1]
  · intro x y
    rw [←Matrix.mulVec_mulVec,hB.2.2,hA.2.2,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]

/-- The exact subgroup used by the two finite elimination proofs. -/
inductive OctCompGenerated : Matrix OIndex OIndex ℝ→Prop
  | one : OctCompGenerated 1
  | rotation (r:Fin 10) (c s:ℝ) (h:c^2+s^2=1) : OctCompGenerated (octRotation r c s)
  | mul {A B} : OctCompGenerated A→OctCompGenerated B→OctCompGenerated (A*B)
  | inverse {A} : OctCompGenerated A→OctCompGenerated A.transpose

theorem oct_choose_rotation (a b:ℝ):
    ∃ c s:ℝ,c^2+s^2=1 ∧ c*a-s*b=Real.sqrt (a^2+b^2) ∧ s*a+c*b=0:=by
  by_cases h:a=0 ∧ b=0
  · exact ⟨1,0,by simp,by simp [h.1,h.2],by simp [h.1,h.2]⟩
  let r:=Real.sqrt (a^2+b^2)
  have hr : 0 < r := by
    apply Real.sqrt_pos.mpr
    by_contra! hn
    exact h ⟨by nlinarith [sq_nonneg b],by nlinarith [sq_nonneg a]⟩
  have hrs:r^2=a^2+b^2:=Real.sq_sqrt (by positivity)
  refine ⟨a/r,-b/r,?_,?_,?_⟩
  · field_simp; nlinarith
  · change a/r*a- -b/r*b=r
    field_simp; nlinarith
  · field_simp; ring

end
end HomogeneousRanders
