import HomogeneousRanders.MetricPairingDerivative

/-!
# True local sine-type scalar Jacobi solution

Use the actual nonautonomous ODE with initial data (0,1).
The solution is positive for sufficiently small positive time by
its genuine initial derivative, so the later quotient by s is valid.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology

theorem localScalarJacobiSolution (κ : ℝ → ℝ)
    (hκ : ContDiffAt ℝ 1 κ 0) :
    ∃ s d : ℝ → ℝ, s 0=0 ∧ d 0=1 ∧ ∃ ε>0,
      ∀ t∈Set.Ioo (-ε) ε, HasDerivAt s (d t) t ∧ HasDerivAt d (-κ t*s t) t := by
  let f := fun t (z : ℝ × ℝ) => (z.2,-κ t*z.1)
  have hf : ContDiffAt ℝ 1 (Function.uncurry f) (0,((0:ℝ),1)) := by
    unfold f Function.uncurry
    exact contDiffAt_snd.snd.prodMk
      (((hκ.comp (0,((0:ℝ),1)) contDiffAt_fst).neg).mul contDiffAt_snd.fst)
  obtain ⟨u,hu0,ε,hε,hu⟩ := localNonautonomousSolution f ((0:ℝ),1) hf
  refine ⟨fun t => (u t).1,fun t => (u t).2,
    congrArg Prod.fst hu0,congrArg Prod.snd hu0,ε,hε,?_⟩
  intro t ht
  have h := hu t ht
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h⟩

theorem initialScalarJacobiPositive (s : ℝ → ℝ)
    (hs : HasDerivAt s 1 0) (h0 : s 0=0) :
    ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), 0<s t := by
  have hlim := hs.tendsto_slope_zero_right
  have hlim' : Tendsto (fun t : ℝ => t⁻¹*s t)
      (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds 1) := by
    simpa [h0,smul_eq_mul] using hlim
  have hpos := hlim'.eventually (lt_mem_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [hpos,self_mem_nhdsWithin] with t ht ht0
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr ht0)).mp ht

end
end HomogeneousRanders
