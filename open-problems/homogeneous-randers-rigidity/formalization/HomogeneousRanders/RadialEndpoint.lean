import HomogeneousRanders.QuaternionicPhaseSolution

/-!
# Removing the radial integration constant at the center

The profile derivative at the center is used through its actual
one-sided derivative. Equality of the derivative along the positive
half interval fixes the affine coefficient. 
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology

theorem radialLinearCenter (ψ : ℝ → ℝ) (C : ℝ)
    (h : ∀ r, 0<r → r<1 → ψ r=1+C*r)
    (h0 : HasDerivAt ψ 0 0) :
    C=0 ∧ ψ 0=1 := by
  let S : Set ℝ := Set.Icc 0 (1/2)
  have hS : UniqueDiffWithinAt ℝ S 0 := by
    have h1 : UniqueDiffOn ℝ S := uniqueDiffOn_Icc (by norm_num)
    exact h1 0 (by norm_num [S])
  have hc : ψ 0=1 := by
    have ha : ContinuousWithinAt (fun r : ℝ => 1+C*r) (Set.Ioo 0 (1/2)) 0 := (show Continuous (fun r : ℝ => 1+C*r) by fun_prop).continuousWithinAt
    have he : ψ =ᶠ[nhdsWithin 0 (Set.Ioo 0 (1/2))] (fun r : ℝ => 1+C*r) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact h r hr.1 (hr.2.trans (by norm_num))
    have hne : NeBot (nhdsWithin (0:ℝ) (Set.Ioo 0 (1/2))) := by
      rw [←mem_closure_iff_nhdsWithin_neBot,closure_Ioo (by norm_num : (0:ℝ)≠1/2)]
      norm_num
    haveI := hne
    have ht := h0.continuousAt.continuousWithinAt (s:=Set.Ioo 0 (1/2))
    have hcongr := ht.tendsto.congr' he
    have hv := tendsto_nhds_unique hcongr ha.tendsto
    simpa using hv
  have hlin : HasDerivAt (fun r : ℝ => 1+C*r) C 0 := by
    simpa only [id_eq,mul_one,zero_add,Pi.add_def] using (hasDerivAt_const (0:ℝ) (1:ℝ)).add ((hasDerivAt_id (0:ℝ)).const_mul C)
  have heq : Set.EqOn ψ (fun r : ℝ => 1+C*r) S := by
    intro r hr
    by_cases hr0 : r=0
    · subst r; simpa using hc
    · exact h r (lt_of_le_of_ne hr.1 (Ne.symm hr0)) (hr.2.trans_lt (by norm_num))
  have hwithin : HasDerivWithinAt ψ C S 0 :=
    hlin.hasDerivWithinAt.congr heq (by simpa using hc)
  exact ⟨(hwithin.derivWithin hS).symm.trans (h0.hasDerivWithinAt.derivWithin hS),hc⟩

theorem normalizedRadialProfile (ψ ψd : ℝ → ℝ)
    (hψ : ∀ r, 0<r → r<1 → HasDerivAt ψ (ψd r) r)
    (hODE : ∀ r, 0<r → r<1 → ψ r-r*ψd r=1)
    (h0 : HasDerivAt ψ 0 0) :
    ∀ r, 0≤r → r<1 → ψ r=1 := by
  obtain ⟨C,hC⟩ := radialLinearInterior ψ ψd hψ hODE
  obtain ⟨hC0,hψ0⟩ := radialLinearCenter ψ C hC h0
  intro r hr hr1
  rcases eq_or_lt_of_le hr with hzero|hpos
  · rw [←hzero]; exact hψ0
  · rw [hC r hpos hr1,hC0,zero_mul,add_zero]

end
end HomogeneousRanders
