import HomogeneousRanders.ActualScalarAngleFamily

/-! Parametric Jacobi angle on a finite time window with an
arbitrary finite-dimensional initial-coordinate parameter. The
actual curvature coefficient on a manifold chart family can be
extended locally before this theorem; differentiability of the
first root need not be assumed. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff Interval
open Set Filter Topology MeasureTheory

theorem scalarAngleDisplacementOnWindow (κ θ : ℝ→ℝ) (R B : ℝ)
    (hR : 0≤R) (hκ : Continuous κ) (hB : ∀ t∈Icc (-R) R,|κ t|≤B)
    (hθ : ∀ t,HasDerivAt θ (scalarJacobiAngleField κ t (θ t)) t)
    (t : ℝ) (ht : t∈Icc (-R) R) : |θ t-θ 0|≤(1+B)*|t| := by
  have hc : Continuous θ := continuous_iff_continuousAt.mpr (fun r=>(hθ r).continuousAt)
  have hF : Continuous (fun r=>scalarJacobiAngleField κ r (θ r)) := by
    unfold scalarJacobiAngleField
    exact ((Real.continuous_cos.comp hc).pow 2).add (hκ.mul ((Real.continuous_sin.comp hc).pow 2))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=t)
    (fun r hr=>hθ r) (hF.intervalIntegrable _ _)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun r=>scalarJacobiAngleField κ r (θ r)) (a:=0) (b:=t) (C:=1+B)
    (fun r hr=>by
      have hsub : r∈Icc (-R) R := by
        change min 0 t<r ∧ r≤max 0 t at hr
        exact ⟨(le_min (by linarith) ht.1).trans hr.1.le,
          hr.2.trans (max_le hR ht.2)⟩
      rw [Real.norm_eq_abs]
      exact (scalarJacobiAngleFieldBound κ r _).trans (add_le_add_left (hB r hsub) 1))
  rw [he,Real.norm_eq_abs,sub_zero] at hb
  exact hb

theorem abstractScalarAngleParametricWindow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    (K : ℝ×E→ℝ) (hK : ContDiff ℝ ∞ K) (z₀ : E) (δ R : ℝ)
    (hδ : 0<δ) (hR : 0<R) :
    ∃ Θ : ℝ×E→ℝ,ContDiff ℝ 1 Θ ∧
      ∀ z∈Metric.closedBall z₀ δ,∃ θ : ℝ→ℝ,θ 0=0 ∧
      (∀ t,HasDerivAt θ (scalarJacobiAngleField (fun s=>K (s,z)) t (θ t)) t) ∧
      ∀ t∈Ioo (-R) R,Θ (t,z)=θ t := by
  let C := Icc (-R) R ×ˢ Metric.closedBall z₀ δ
  have hC : IsCompact C := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨B,hB⟩ := hC.bddAbove_image hK.continuous.norm.continuousOn
  let D := max B 0
  have hD : 0≤D := (norm_nonneg (K (0,z₀))).trans ((hB ⟨(0,z₀),⟨⟨by linarith,hR.le⟩,Metric.mem_closedBall_self hδ.le⟩,rfl⟩).trans (le_max_left _ _))
  let M := (1+D)*R+1
  let W := fun p : (ℝ×E)×ℝ=>(((1:ℝ),(0:E)),Real.cos p.2^2+K p.1*Real.sin p.2^2)
  have hW : ContDiff ℝ ∞ W := by
    unfold W
    exact contDiff_const.prodMk (((Real.contDiff_cos.comp contDiff_snd).pow 2).add
      ((hK.comp contDiff_fst).mul ((Real.contDiff_sin.comp contDiff_snd).pow 2)))
  let Q := C ×ˢ Icc (-M) M
  have hQ : IsCompact Q := hC.prod isCompact_Icc
  obtain ⟨A,hA,hAC,hEq⟩ := smoothCompactExtensionOfOpenLocal Q hQ W
    (fun _ _=>⟨W,Filter.Eventually.of_forall (fun _ => ⟨hW.contDiffAt,fun _ => rfl⟩)⟩)
  obtain ⟨flow,h0,hFlow,hAll⟩ := smoothCompactActualFlowC1 A hA hAC
  obtain ⟨L,hL⟩ := hA.lipschitzWith_of_hasCompactSupport hAC (by simp)
  let Θ := fun p : ℝ×E=>(flow ((0,p.2),0) p.1).2
  have hΘ : ContDiff ℝ 1 Θ := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    have hm : ContDiffAt ℝ 1 (fun q : ℝ×E=>(q.1,(((0:ℝ),q.2),(0:ℝ)))) p :=
      contDiffAt_fst.prodMk ((contDiffAt_const.prodMk contDiffAt_snd).prodMk contDiffAt_const)
    have h := (actualJointTimeInitialContDiffAt A hA hAC flow h0 hFlow p.1 ((0,p.2),0)).comp p hm
    exact h.snd
  refine ⟨Θ,hΘ,?_⟩
  intro z hz
  let κ := fun t=>K (t,z)
  have hκ : Continuous κ := hK.continuous.comp (continuous_id.prodMk continuous_const)
  have hBD : ∀ t∈Icc (-R) R,|κ t|≤D := by
    intro t ht
    rw [←Real.norm_eq_abs]
    exact (hB ⟨(t,z),⟨ht,hz⟩,rfl⟩).trans (le_max_left _ _)
  obtain ⟨θ,hθ0,hθ⟩ := scalarJacobiAngleGlobal κ hκ 0
  let w := fun t : ℝ=>((t,z),θ t)
  have hw0 : w 0=((0,z),0) := by simp [w,hθ0]
  have hw : ∀ t∈Ioo (-R) R,HasDerivAt w (A (w t)) t := by
    intro t ht
    have htC : t∈Icc (-R) R := ⟨ht.1.le,ht.2.le⟩
    have hθB := scalarAngleDisplacementOnWindow κ θ R D hR.le hκ hBD hθ t htC
    rw [hθ0,sub_zero] at hθB
    have hm : |θ t|≤M := hθB.trans (by
      have hh := mul_le_mul_of_nonneg_left (abs_le.mpr htC) (show 0≤1+D by positivity)
      unfold M;linarith)
    have hmem : w t∈Q := ⟨⟨htC,hz⟩,abs_le.mp hm⟩
    rw [←hEq hmem]
    change HasDerivAt w (W (w t)) t
    exact ((hasDerivAt_id t).prodMk (hasDerivAt_const t z)).prodMk (hθ t)
  refine ⟨θ,hθ0,hθ,?_⟩
  intro t ht
  have he := ODE_solution_unique_of_mem_Ioo (v:=fun (_:ℝ)=>A)
    (s:=fun _=>(univ:Set ((ℝ×E)×ℝ))) (fun _ _=>hL.lipschitzOnWith)
    (show (0:ℝ)∈Ioo (-R) R from ⟨by linarith,hR⟩)
    (fun r hr=>⟨hFlow ((0,z),0) r,mem_univ _⟩)
    (fun r hr=>⟨hw r hr,mem_univ _⟩)
    ((h0 ((0,z),0)).trans hw0.symm) ht
  exact congrArg Prod.snd he

end
end HomogeneousRanders
