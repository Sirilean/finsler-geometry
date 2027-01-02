import HomogeneousRanders.BoundedGlobalODE
import HomogeneousRanders.ScalarJacobiFundamental

/-! Global scalar Jacobi existence without postulating a global
linear ODE theorem: solve the bounded direction angle on every
finite interval, then glue by uniqueness. The radial amplitude
is supplied by a single explicit exponential integral. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set MeasureTheory
open scoped Interval

def scalarJacobiAngleField (κ : ℝ → ℝ) (t θ : ℝ) : ℝ :=
  Real.cos θ ^ 2+κ t*Real.sin θ ^ 2

theorem scalarJacobiAngleFieldBound (κ : ℝ → ℝ) (t θ : ℝ) :
    |scalarJacobiAngleField κ t θ|≤1+|κ t| := by
  have hsin : Real.sin θ ^ 2≤1 := by nlinarith [Real.sin_sq_add_cos_sq θ,sq_nonneg (Real.cos θ)]
  have hcos : Real.cos θ ^ 2≤1 := by nlinarith [Real.sin_sq_add_cos_sq θ,sq_nonneg (Real.sin θ)]
  unfold scalarJacobiAngleField
  calc
    _ ≤ |Real.cos θ ^ 2|+|κ t*Real.sin θ ^ 2| := abs_add_le _ _
    _ = Real.cos θ ^ 2+|κ t| *Real.sin θ ^ 2 := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg (Real.cos θ)),abs_of_nonneg (sq_nonneg (Real.sin θ))]
    _ ≤ _ := add_le_add hcos (by simpa using mul_le_mul_of_nonneg_left hsin (abs_nonneg (κ t)))

theorem scalarJacobiAngleFieldDerivative (κ : ℝ → ℝ) (t θ : ℝ) :
    HasDerivAt (scalarJacobiAngleField κ t)
      (2*(κ t-1)*Real.sin θ*Real.cos θ) θ := by
  have h := ((Real.hasDerivAt_cos θ).pow 2).add (((Real.hasDerivAt_sin θ).pow 2).const_mul (κ t))
  convert h using 1; ring

theorem scalarJacobiAngleFieldLipschitz (κ : ℝ → ℝ) (t : ℝ) (B : NNReal)
    (hB : |κ t|≤(B:ℝ)) :
    LipschitzWith (2*(B+1)) (scalarJacobiAngleField κ t) := by
  apply lipschitzWith_of_nnnorm_deriv_le
  · intro θ
    exact (scalarJacobiAngleFieldDerivative κ t θ).differentiableAt
  · intro θ
    change ‖deriv (scalarJacobiAngleField κ t) θ‖≤(2*(B+1):NNReal)
    rw [(scalarJacobiAngleFieldDerivative κ t θ).deriv,Real.norm_eq_abs]
    push_cast
    have hκ : |κ t-1|≤(B:ℝ)+1 := by
      calc
        _ ≤ |κ t|+|(1:ℝ)| := by simpa [sub_eq_add_neg] using abs_add_le (κ t) (-1:ℝ)
        _ ≤ _ := by simpa using add_le_add_right hB 1
    calc
      _ = 2*|κ t-1| *|Real.sin θ| *|Real.cos θ| := by simp [abs_mul]
      _ ≤ 2*((B:ℝ)+1)*1*1 := by
        gcongr <;> first | exact hκ | exact Real.abs_sin_le_one _ | exact Real.abs_cos_le_one _
      _ = _ := by ring

theorem scalarJacobiAngleFinite (κ : ℝ → ℝ) (hκ : Continuous κ) (θ₀ : ℝ)
    (R : NNReal) (hR : 0<R) :
    ∃ θ : ℝ → ℝ, θ 0=θ₀ ∧ ∀ t∈Ioo (-(R:ℝ)) (R:ℝ),
      HasDerivAt θ (scalarJacobiAngleField κ t (θ t)) t := by
  have hrc : (0:ℝ)∈Icc (-(R:ℝ)) (R:ℝ) := by have hr : (0:ℝ) < R := (by exact_mod_cast hR); exact ⟨neg_nonpos.mpr hr.le,hr.le⟩
  obtain ⟨t₀,ht₀,hmax⟩ := isCompact_Icc.exists_isMaxOn (⟨0,hrc⟩ : (Icc (-(R:ℝ)) (R:ℝ)).Nonempty)
    hκ.abs.continuousOn
  let B : NNReal := ⟨|κ t₀|,abs_nonneg _⟩
  have hB : ∀ t∈Icc (-(R:ℝ)) (R:ℝ), |κ t|≤(B:ℝ) := fun t ht => hmax ht
  let z₀ : Icc (-(R:ℝ)) (R:ℝ) := ⟨0,hrc⟩
  have hpl : IsPicardLindelof (scalarJacobiAngleField κ) z₀ θ₀ ((B+1)*R) 0 (B+1) (2*(B+1)) := by
    refine ⟨fun t ht => (scalarJacobiAngleFieldLipschitz κ t B (hB t ht)).lipschitzOnWith,
      ?_,?_,?_⟩
    · intro x hx
      unfold scalarJacobiAngleField
      exact (continuous_const.add (hκ.mul continuous_const)).continuousOn
    · intro t ht x hx
      rw [Real.norm_eq_abs]
      exact (scalarJacobiAngleFieldBound κ t x).trans (by change 1+|κ t|≤(B:ℝ)+1; linarith [hB t ht])
    · simp [z₀]
  obtain ⟨θ,hθ0,hθ⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨θ,hθ0,fun t ht => (hθ t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

theorem scalarJacobiAngleGlobal (κ : ℝ → ℝ) (hκ : Continuous κ) (θ₀ : ℝ) :
    ∃ θ : ℝ → ℝ, θ 0=θ₀ ∧ ∀ t, HasDerivAt θ (scalarJacobiAngleField κ t (θ t)) t := by
  classical
  have hex : ∀ n : ℕ, ∃ θ : ℝ → ℝ, θ 0=θ₀ ∧
      ∀ t∈Ioo (-((n:ℝ)+1)) ((n:ℝ)+1), HasDerivAt θ (scalarJacobiAngleField κ t (θ t)) t := by
    intro n
    simpa using scalarJacobiAngleFinite κ hκ θ₀ ((n:NNReal)+1) (by positivity)
  choose θ hθ0 hθ using hex
  have hagree : ∀ m n : ℕ, ∀ t∈Ioo (-((m:ℝ)+1)) ((m:ℝ)+1),
      t∈Ioo (-((n:ℝ)+1)) ((n:ℝ)+1) → θ m t=θ n t := by
    intro m n t htm htn
    let R : ℝ := min ((m:ℝ)+1) ((n:ℝ)+1)
    have hR : 0<R := by unfold R; positivity
    have hR1 : R≤(m:ℝ)+1 := min_le_left _ _
    have hR2 : R≤(n:ℝ)+1 := min_le_right _ _
    obtain ⟨t₀,ht₀,hmax⟩ := isCompact_Icc.exists_isMaxOn
      (⟨0,⟨by linarith,hR.le⟩⟩ : (Icc (-R) R).Nonempty) hκ.abs.continuousOn
    let B : NNReal := ⟨|κ t₀|,abs_nonneg _⟩
    have hB : ∀ s∈Icc (-R) R, |κ s|≤(B:ℝ) := fun s hs => hmax hs
    have hm : ∀ s∈Ioo (-R) R, HasDerivAt (θ m) (scalarJacobiAngleField κ s (θ m s)) s ∧
        θ m s∈(Set.univ:Set ℝ) := fun s hs =>
      ⟨hθ m s ⟨by linarith [hs.1],hs.2.trans_le hR1⟩,Set.mem_univ _⟩
    have hn : ∀ s∈Ioo (-R) R, HasDerivAt (θ n) (scalarJacobiAngleField κ s (θ n s)) s ∧
        θ n s∈(Set.univ:Set ℝ) := fun s hs =>
      ⟨hθ n s ⟨by linarith [hs.1],hs.2.trans_le hR2⟩,Set.mem_univ _⟩
    have h := ODE_solution_unique_of_mem_Ioo (v:=scalarJacobiAngleField κ)
      (s:=fun _ => (Set.univ:Set ℝ))
      (fun s hs => (scalarJacobiAngleFieldLipschitz κ s B (hB s ⟨hs.1.le,hs.2.le⟩)).lipschitzOnWith)
      (show (0:ℝ)∈Ioo (-R) R from ⟨by linarith,hR⟩)
      hm hn ((hθ0 m).trans (hθ0 n).symm)
    exact h ⟨neg_lt.mp (lt_min (neg_lt.mp htm.1) (neg_lt.mp htn.1)), lt_min htm.2 htn.2⟩
  let N := fun t : ℝ => Classical.choose (exists_nat_gt |t|)
  have hN : ∀ t : ℝ, t∈Ioo (-((N t:ℝ)+1)) ((N t:ℝ)+1) := by
    intro t
    have h := Classical.choose_spec (exists_nat_gt |t|)
    change |t|<(N t:ℝ) at h
    exact ⟨by linarith [neg_abs_le t],by linarith [le_abs_self t]⟩
  let φ := fun t => θ (N t) t
  refine ⟨φ,hθ0 (N 0),?_⟩
  intro t
  let n := N t
  have ht := hN t
  have he : φ=ᶠ[nhds t] θ n := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact hagree (N r) n r (hN r) hr
  have h := (hθ n t ht).congr_of_eventuallyEq he
  simpa only [he.eq_of_nhds] using h

end
end HomogeneousRanders
