import HomogeneousRanders.ActualSphereActionRealSU2Ladder

/-! Exact real su(2) ladder weights and coefficient recurrence.
If a vector-pair is killed by the raising operator, applying
the lowering operator k+1 times and then raising yields
-λ(k+1)(2μ-kλ) times its k-th lower iterate. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

variable {V:Type*} [AddCommGroup V] [Module ℝ V]

def actualRealLadderIter (L:V×V→ₗ[ℝ]V×V) (p:V×V):ℕ→V×V
  | 0=>p
  | k+1=>L (actualRealLadderIter L p k)

theorem actualRealLadderIter_zero (L:V×V→ₗ[ℝ]V×V) (p:V×V) :
    actualRealLadderIter L p 0=p:=rfl

theorem actualRealLadderIter_succ (L:V×V→ₗ[ℝ]V×V) (p:V×V) (k:ℕ):
    actualRealLadderIter L p (k+1)=L (actualRealLadderIter L p k):=rfl

theorem actualRealLower_iter_weight {A P Q:V→ₗ[ℝ]V} {«λ» μ:ℝ}
    (h:ActualRealSU2Triple A P Q «λ») (p:V×V) (hp:actualRealWeight A μ p):
    ∀ k:ℕ,actualRealWeight A (μ-(k:ℝ)*«λ») (actualRealLadderIter (actualRealLower P Q) p k):=by
  intro k
  induction k with
  | zero=>simpa [actualRealLadderIter] using hp
  | succ k ih=>
    rw [actualRealLadderIter_succ]
    have he:=actualRealLower_weight h _ ih
    convert he using 1
    push_cast
    ring

theorem actualRealRaise_iter_weight {A P Q:V→ₗ[ℝ]V} {«λ» μ:ℝ}
    (h:ActualRealSU2Triple A P Q «λ») (p:V×V) (hp:actualRealWeight A μ p):
    ∀ k:ℕ,actualRealWeight A (μ+(k:ℝ)*«λ») (actualRealLadderIter (actualRealRaise P Q) p k):=by
  intro k
  induction k with
  | zero=>simpa [actualRealLadderIter] using hp
  | succ k ih=>
    rw [actualRealLadderIter_succ]
    have he:=actualRealRaise_weight h _ ih
    convert he using 1
    push_cast
    ring

theorem actualRealLadder_highest_recurrence {A P Q:V→ₗ[ℝ]V} {«λ» μ:ℝ}
    (h:ActualRealSU2Triple A P Q «λ») (p:V×V) (hp:actualRealWeight A μ p)
    (hTop:actualRealRaise P Q p=0):
    ∀ k:ℕ,actualRealRaise P Q (actualRealLadderIter (actualRealLower P Q) p (k+1))=
      (-«λ»*((k:ℝ)+1)*(2*μ-(k:ℝ)*«λ»)) • actualRealLadderIter (actualRealLower P Q) p k:=by
  let L:=actualRealLower P Q
  let R:=actualRealRaise P Q
  intro k
  induction k with
  | zero=>
    have hC:=actualRealLadder_commutator h p hp
    change R (L p)-L (R p)=(-2*«λ»*μ) • p at hC
    rw [show R p=0 from hTop,map_zero,sub_zero] at hC
    simpa only [actualRealLadderIter,Nat.cast_zero,zero_add,zero_mul,sub_zero,mul_one,show -«λ»*(2*μ)=-2*«λ»*μ by ring] using hC
  | succ k ih=>
    let q:=actualRealLadderIter L p (k+1)
    have hq:=actualRealLower_iter_weight h p hp (k+1)
    have hC:=actualRealLadder_commutator h q hq
    have hqL:q=L (actualRealLadderIter L p k):=rfl
    have hqR:R q=(-«λ»*((k:ℝ)+1)*(2*μ-(k:ℝ)*«λ»)) • actualRealLadderIter L p k:=ih
    change R (L q)-L (R q)=(-2*«λ»*(μ-((k+1:ℕ):ℝ)*«λ»)) • q at hC
    have hR:R (L q)=L (R q)+(-2*«λ»*(μ-((k+1:ℕ):ℝ)*«λ»)) • q:=by
      rw [←hC]
      abel
    change R (L q)=_
    rw [hR,hqR,map_smul,←hqL,←add_smul]
    congr 1
    push_cast
    ring

theorem actualRealLadderIter_firstZero (L:V×V→ₗ[ℝ]V×V) (p:V×V)
    (hp:p≠0) (hExists:∃ k,actualRealLadderIter L p k=0):
    ∃ k,actualRealLadderIter L p k≠0∧actualRealLadderIter L p (k+1)=0:=by
  obtain ⟨n,hn⟩:=hExists
  induction n with
  | zero=>exact False.elim (hp hn)
  | succ k ih=>
    by_cases hk:actualRealLadderIter L p k=0
    · exact ih hk
    · exact ⟨k,hk,hn⟩

theorem actualRealLadderIter_zero_persists (L:V×V→ₗ[ℝ]V×V) (p:V×V)
    (a:ℕ) (ha:actualRealLadderIter L p a=0):
    ∀ b,actualRealLadderIter L p (a+b)=0:=by
  intro b
  induction b with
  | zero=>simpa using ha
  | succ b ih=>rw [Nat.add_succ,actualRealLadderIter_succ,ih,map_zero]

theorem actualRealLadderIter_nonzero_before (L:V×V→ₗ[ℝ]V×V) (p:V×V)
    {a b:ℕ} (hab:a≤b) (hb:actualRealLadderIter L p b≠0):
    actualRealLadderIter L p a≠0:=by
  intro ha
  exact hb (by simpa [Nat.add_sub_of_le hab] using
    actualRealLadderIter_zero_persists L p a ha (b-a))

end
end HomogeneousRanders
