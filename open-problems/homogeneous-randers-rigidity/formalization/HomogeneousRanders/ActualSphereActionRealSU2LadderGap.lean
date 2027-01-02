import HomogeneousRanders.ActualSphereActionRealSU2LadderIteration

/-! Elementary finite-dimensional su(2) weight-gap obstruction:
operator norm bounds force every real raising/lowering chain
to stop. The exact recurrence gives 2μ=Nλ. The middle nonzero
iterate has weight zero (N even) or λ/2 (N odd). Consequently
a real su(2)-representation with no zero or smaller absolute
weights has no nonzero real weight-pairs. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem actualRealWeight_bound (A:V→ₗ[ℝ]V) (μ:ℝ) (p:V×V)
    (hp:p≠0) (hw:actualRealWeight A μ p):
    |μ|≤‖A.toContinuousLinearMap‖:=by
  let L:=A.toContinuousLinearMap
  have h1:=L.le_opNorm p.1
  have h2:=L.le_opNorm p.2
  change ‖A p.1‖≤‖L‖*‖p.1‖ at h1
  change ‖A p.2‖≤‖L‖*‖p.2‖ at h2
  rw [hw.1,norm_smul,Real.norm_eq_abs] at h1
  rw [hw.2,norm_smul,Real.norm_eq_abs,abs_neg] at h2
  rcases le_total ‖p.1‖ ‖p.2‖ with h|h
  · have hp2:0<‖p.2‖:=by
      by_contra! hn
      have h2z:p.2=0:=norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
      have h1z:p.1=0:=norm_eq_zero.mp (le_antisymm (h.trans hn) (norm_nonneg _))
      exact hp (Prod.ext h1z h2z)
    have hle:|μ| *‖p.2‖≤‖L‖*‖p.2‖:=
      h1.trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
    exact le_of_mul_le_mul_right hle hp2
  · have hp1:0<‖p.1‖:=by
      by_contra! hn
      have h1z:p.1=0:=norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
      have h2z:p.2=0:=norm_eq_zero.mp (le_antisymm (h.trans hn) (norm_nonneg _))
      exact hp (Prod.ext h1z h2z)
    have hle:|μ| *‖p.1‖≤‖L‖*‖p.1‖:=
      h2.trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
    exact le_of_mul_le_mul_right hle hp1

theorem actualRealRaise_iter_eventually_zero {A P Q:V→ₗ[ℝ]V} {«λ» μ:ℝ}
    (h:ActualRealSU2Triple A P Q «λ») («hλ»:0<«λ») (p:V×V)
    (hw:actualRealWeight A μ p):
    ∃ k,actualRealLadderIter (actualRealRaise P Q) p k=0:=by
  obtain ⟨k,hk⟩:=exists_nat_gt ((‖A.toContinuousLinearMap‖+|μ|+1)/«λ»)
  refine ⟨k,?_⟩
  by_contra hp
  have hb:=actualRealWeight_bound A (μ+(k:ℝ)*«λ») _ hp (actualRealRaise_iter_weight h p hw k)
  have hK:‖A.toContinuousLinearMap‖+|μ|+1<(k:ℝ)*«λ»:=(div_lt_iff₀ «hλ»).mp hk
  have hU:μ+(k:ℝ)*«λ»≤‖A.toContinuousLinearMap‖:=(abs_le.mp hb).2
  linarith [neg_abs_le μ]

theorem actualRealLower_iter_eventually_zero {A P Q:V→ₗ[ℝ]V} {«λ» μ:ℝ}
    (h:ActualRealSU2Triple A P Q «λ») («hλ»:0<«λ») (p:V×V)
    (hw:actualRealWeight A μ p):
    ∃ k,actualRealLadderIter (actualRealLower P Q) p k=0:=by
  obtain ⟨k,hk⟩:=exists_nat_gt ((‖A.toContinuousLinearMap‖+|μ|+1)/«λ»)
  refine ⟨k,?_⟩
  by_contra hp
  have hb:=actualRealWeight_bound A (μ-(k:ℝ)*«λ») _ hp (actualRealLower_iter_weight h p hw k)
  have hK:‖A.toContinuousLinearMap‖+|μ|+1<(k:ℝ)*«λ»:=(div_lt_iff₀ «hλ»).mp hk
  have hL:-‖A.toContinuousLinearMap‖≤μ-(k:ℝ)*«λ»:=(abs_le.mp hb).1
  linarith [le_abs_self μ]

theorem actualRealSU2Triple_weightGap_empty {A P Q:V→ₗ[ℝ]V} {«λ»:ℝ}
    (h:ActualRealSU2Triple A P Q «λ») («hλ»:0<«λ»)
    (hGap:∀ (μ:ℝ) (p:V×V),p≠0→actualRealWeight A μ p→«λ»≤|μ|):
    ∀ (μ:ℝ) (p:V×V),actualRealWeight A μ p→p=0:=by
  intro μ p hp
  by_contra hp0
  obtain ⟨k,hk,hk1⟩:=actualRealLadderIter_firstZero (actualRealRaise P Q) p hp0
    (actualRealRaise_iter_eventually_zero h «hλ» p hp)
  let q:=actualRealLadderIter (actualRealRaise P Q) p k
  let ν:=μ+(k:ℝ)*«λ»
  have hq:actualRealWeight A ν q:=actualRealRaise_iter_weight h p hp k
  have hq0:q≠0:=hk
  have hTop:actualRealRaise P Q q=0:=hk1
  obtain ⟨N,hN,hN1⟩:=actualRealLadderIter_firstZero (actualRealLower P Q) q hq0
    (actualRealLower_iter_eventually_zero h «hλ» q hq)
  have hrec:=actualRealLadder_highest_recurrence h q hq hTop N
  rw [hN1,map_zero] at hrec
  have hCoef:-«λ»*((N:ℝ)+1)*(2*ν-(N:ℝ)*«λ»)=0:=
    (smul_eq_zero.mp hrec.symm).resolve_right hN
  have hμ:2*ν=(N:ℝ)*«λ»:=by
    have hA: -«λ»*((N:ℝ)+1)≠0:=mul_ne_zero (neg_ne_zero.mpr «hλ».ne') (by positivity)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hCoef).resolve_left hA)
  let j:=N/2
  have hj:j≤N:=Nat.div_le_self _ _
  have hMid0:actualRealLadderIter (actualRealLower P Q) q j≠0:=
    actualRealLadderIter_nonzero_before _ _ hj hN
  have hMid:=actualRealLower_iter_weight h q hq j
  have hBound:=hGap (ν-(j:ℝ)*«λ») _ hMid0 hMid
  have hParity:N=2*j∨N=2*j+1:=by dsimp [j];omega
  rcases hParity with he|ho
  · have heR:(N:ℝ)=2*(j:ℝ):=by exact_mod_cast he
    have hM:ν-(j:ℝ)*«λ»=0:=by rw [heR] at hμ;nlinarith
    rw [hM,abs_zero] at hBound
    linarith
  · have hoR:(N:ℝ)=2*(j:ℝ)+1:=by exact_mod_cast ho
    have hM:ν-(j:ℝ)*«λ»=«λ»/2:=by rw [hoR] at hμ;nlinarith
    rw [hM,abs_of_pos (by positivity)] at hBound
    linarith

end
end HomogeneousRanders
