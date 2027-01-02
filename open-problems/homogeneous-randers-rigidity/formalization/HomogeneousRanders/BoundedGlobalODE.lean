import HomogeneousRanders.BoundedAmbientExtension
import Mathlib.Analysis.ODE.Gronwall

/-! Global existence for a bounded Lipschitz vector field from
ordinary finite-interval Picard--Lindelöf and uniqueness. This
does not use the later global-flow theorem or introduce any
extra mathematical premise for the actual compact tangent field. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology

theorem boundedLipschitzFiniteODE {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (A : E → E) (L B R : NNReal) (hR : 0<R)
    (hL : LipschitzWith L A) (hB : ∀ z, ‖A z‖≤(B:ℝ)) (z : E) :
    ∃ u : ℝ → E, u 0=z ∧ ∀ t∈Set.Ioo (-(R:ℝ)) (R:ℝ),
      HasDerivAt u (A (u t)) t := by
  let t₀ : Set.Icc (-(R:ℝ)) (R:ℝ) := ⟨0,by have hr : (0:ℝ) < R := (by exact_mod_cast hR); exact ⟨neg_nonpos.mpr hr.le,hr.le⟩⟩
  have hpl : IsPicardLindelof (fun (_ : ℝ) => A) t₀ z (B*R) 0 B L := by
    refine ⟨fun _ _ => hL.lipschitzOnWith,fun _ _ => continuous_const.continuousOn,
      fun _ _ w _ => hB w,?_⟩
    simp [t₀]
  obtain ⟨u,hu0,hu⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨u,hu0,?_⟩
  intro t ht
  exact (hu t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem boundedLipschitzGlobalODE {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (A : E → E) (L B : NNReal)
    (hL : LipschitzWith L A) (hB : ∀ z, ‖A z‖≤(B:ℝ)) (z : E) :
    ∃ u : ℝ → E, u 0=z ∧ ∀ t : ℝ, HasDerivAt u (A (u t)) t := by
  classical
  have hex : ∀ n : ℕ, ∃ u : ℝ → E, u 0=z ∧
      ∀ t∈Set.Ioo (-((n:ℝ)+1)) ((n:ℝ)+1), HasDerivAt u (A (u t)) t := by
    intro n
    simpa using boundedLipschitzFiniteODE A L B ((n:NNReal)+1) (by positivity) hL hB z
  choose u hu0 hdu using hex
  have hagree : ∀ m n : ℕ, ∀ t∈Set.Ioo (-((m:ℝ)+1)) ((m:ℝ)+1),
      t∈Set.Ioo (-((n:ℝ)+1)) ((n:ℝ)+1) → u m t=u n t := by
    intro m n t htm htn
    let R : ℝ := min ((m:ℝ)+1) ((n:ℝ)+1)
    have hR : 0<R := by unfold R; positivity
    have hR1 : R≤(m:ℝ)+1 := min_le_left _ _
    have hR2 : R≤(n:ℝ)+1 := min_le_right _ _
    have hm : ∀ s∈Set.Ioo (-R) R, HasDerivAt (u m) (A (u m s)) s ∧ u m s∈(Set.univ:Set E) :=
      fun s hs => ⟨hdu m s ⟨by linarith [hs.1],hs.2.trans_le hR1⟩,Set.mem_univ _⟩
    have hn : ∀ s∈Set.Ioo (-R) R, HasDerivAt (u n) (A (u n s)) s ∧ u n s∈(Set.univ:Set E) :=
      fun s hs => ⟨hdu n s ⟨by linarith [hs.1],hs.2.trans_le hR2⟩,Set.mem_univ _⟩
    have h := ODE_solution_unique_of_mem_Ioo
      (v:=fun (_:ℝ) => A) (s:=fun _ => (Set.univ:Set E))
      (fun _ _ => hL.lipschitzOnWith)
      (show (0:ℝ)∈Set.Ioo (-R) R from ⟨by linarith,hR⟩)
      hm hn ((hu0 m).trans (hu0 n).symm)
    exact h ⟨neg_lt.mp (lt_min (neg_lt.mp htm.1) (neg_lt.mp htn.1)),
      lt_min htm.2 htn.2⟩
  let N := fun t : ℝ => Classical.choose (exists_nat_gt |t|)
  have hN : ∀ t : ℝ, t∈Set.Ioo (-((N t:ℝ)+1)) ((N t:ℝ)+1) := by
    intro t
    have h := Classical.choose_spec (exists_nat_gt |t|)
    change |t|<(N t:ℝ) at h
    exact ⟨by linarith [neg_abs_le t],by linarith [le_abs_self t]⟩
  let γ := fun t : ℝ => u (N t) t
  refine ⟨γ,hu0 (N 0),?_⟩
  intro t
  let n := N t
  have ht : t∈Set.Ioo (-((n:ℝ)+1)) ((n:ℝ)+1) := hN t
  have he : γ =ᶠ[nhds t] u n := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact hagree (N r) n r (hN r) hr
  have h := (hdu n t ht).congr_of_eventuallyEq he
  simpa only [he.eq_of_nhds] using h

end
end HomogeneousRanders
