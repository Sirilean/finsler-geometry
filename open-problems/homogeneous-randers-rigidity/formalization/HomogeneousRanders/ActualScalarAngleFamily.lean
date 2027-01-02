import HomogeneousRanders.ActualSmoothScalarPhase
import HomogeneousRanders.ActualJointTimeInitialFlow

/-! On any bounded time window, the actual Jacobi phase is the
restriction of a jointly C1 autonomous flow. The auxiliary angle
has bounded speed. The compact support is a genuine cutoff outside
the actual unit-phase cylinder; uniqueness registers it exactly. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff Interval
open Filter Topology Set MeasureTheory

theorem scalarAngleDisplacement (κ θ : ℝ→ℝ) (B : ℝ)
    (hκ : Continuous κ) (hB : ∀ t,|κ t|≤B)
    (hθ : ∀ t,HasDerivAt θ (scalarJacobiAngleField κ t (θ t)) t)
    (t : ℝ) : |θ t-θ 0|≤(1+B)*|t| := by
  have hc : Continuous θ := continuous_iff_continuousAt.mpr (fun t=>(hθ t).continuousAt)
  have hF : Continuous (fun r=>scalarJacobiAngleField κ r (θ r)) := by
    unfold scalarJacobiAngleField
    exact ((Real.continuous_cos.comp hc).pow 2).add (hκ.mul ((Real.continuous_sin.comp hc).pow 2))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=t)
    (fun r hr=>hθ r) (hF.intervalIntegrable _ _)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun r=>scalarJacobiAngleField κ r (θ r)) (a:=0) (b:=t) (C:=1+B)
    (fun r _ => by
      rw [Real.norm_eq_abs]
      exact (scalarJacobiAngleFieldBound κ r _).trans (add_le_add_left (hB r) 1))
  rw [he,Real.norm_eq_abs,sub_zero] at hb
  exact hb

theorem actualScalarAngleFamilyOnWindow {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hflag : ScalarFlag n F) (hn : 2≤n)
    (P : ActualUnitFlowFamily F hflag.1) (R : ℝ) (hR : 0<R) :
    ∃ Θ : ℝ×(Vec ι×Vec ι)→ℝ,
      ContDiff ℝ 1 Θ ∧
      ∀ z (hz : z∈finslerUnitTangentLocus F),∃ θ : ℝ→ℝ,
        θ 0=0 ∧
        (∀ t,HasDerivAt θ (scalarJacobiAngleField
          (actualGlobalScalarGeneral F hflag hn (fun r=>(P.flow z r).1)
            (P.geodesic z hz).1) t (θ t)) t) ∧
        ∀ t∈Ioo (-R) R,Θ (t,z)=θ t := by
  obtain ⟨K,hK,hKC,hKreg⟩ := actualSmoothUnitScalarExtension F hflag hn P
  obtain ⟨B,hB⟩ := compactSupportBounded K hK.continuous hKC
  let U := fun p : (Vec ι×Vec ι)×ℝ=>
    (P.A p.1,Real.cos p.2^2+K p.1*Real.sin p.2^2)
  have hU : ContDiff ℝ ∞ U := by
    unfold U
    exact (P.smoothA.comp contDiff_fst).prodMk
      (((Real.contDiff_cos.comp contDiff_snd).pow 2).add
        ((hK.comp contDiff_fst).mul ((Real.contDiff_sin.comp contDiff_snd).pow 2)))
  let M := (1+(B:ℝ))*R+1
  have hM : 0<M := by unfold M;positivity
  let Q := finslerUnitTangentLocus F ×ˢ Icc (-M) M
  have hQ : IsCompact Q := (actualFinslerUnitTangentCompact F).prod isCompact_Icc
  obtain ⟨A,hA,hAC,hEq⟩ := smoothCompactExtensionOfOpenLocal Q hQ U
    (fun _ _=>⟨U,Filter.Eventually.of_forall (fun _ => ⟨hU.contDiffAt,fun _ => rfl⟩)⟩)
  obtain ⟨flow,h0,hD,hAll⟩ := smoothCompactActualFlowC1 A hA hAC
  obtain ⟨L,hL⟩ := hA.lipschitzWith_of_hasCompactSupport hAC (by simp)
  let Θ := fun p : ℝ×(Vec ι×Vec ι)=>(flow (p.2,0) p.1).2
  have hΘ : ContDiff ℝ 1 Θ := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    have hm : ContDiffAt ℝ 1 (fun q : ℝ×(Vec ι×Vec ι)=>(q.1,(q.2,(0:ℝ)))) p :=
      contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)
    have h := (actualJointTimeInitialContDiffAt A hA hAC flow h0 hD p.1 (p.2,0)).comp p hm
    exact h.snd
  refine ⟨Θ,hΘ,?_⟩
  intro z hz
  let κ := actualGlobalScalarGeneral F hflag hn (fun r=>(P.flow z r).1) (P.geodesic z hz).1
  have hκ := (actualGlobalScalarGeneralSmooth F hflag hn _ (P.geodesic z hz).1).continuous
  obtain ⟨θ,hθ0,hθ⟩ := scalarJacobiAngleGlobal κ hκ 0
  have hBκ : ∀ t,|κ t|≤(B:ℝ) := by
    intro t
    unfold κ
    rw [←hKreg z hz t,←Real.norm_eq_abs]
    exact hB _
  let w := fun t=>(P.flow z t,θ t)
  have hw0 : w 0=(z,0) := by simp [w,hθ0,P.initial]
  have hw : ∀ t∈Ioo (-R) R,HasDerivAt w (A (w t)) t := by
    intro t ht
    have hθB := scalarAngleDisplacement κ θ (B:ℝ) hκ hBκ hθ t
    rw [hθ0,sub_zero] at hθB
    have hmem : w t∈Q := by
      constructor
      · exact P.unitInvariant z hz t
      · have hab : |t|<R := abs_lt.mpr ht
        have hh : |θ t|≤M := hθB.trans (by
          unfold M
          nlinarith [mul_le_mul_of_nonneg_left hab.le (show 0≤1+(B:ℝ) by positivity)])
        exact abs_le.mp hh
    rw [←hEq hmem]
    change HasDerivAt w (U (w t)) t
    unfold U w
    rw [hKreg z hz t]
    exact (P.solution z t).prodMk (hθ t)
  refine ⟨θ,hθ0,hθ,?_⟩
  intro t ht
  have he := ODE_solution_unique_of_mem_Ioo (v:=fun (_:ℝ)=>A)
    (s:=fun _=>(Set.univ:Set ((Vec ι×Vec ι)×ℝ)))
    (fun _ _=>hL.lipschitzOnWith)
    (show (0:ℝ)∈Ioo (-R) R from ⟨by linarith,hR⟩)
    (fun r hr=>⟨hD (z,0) r,mem_univ _⟩)
    (fun r hr=>⟨hw r hr,mem_univ _⟩)
    ((h0 (z,0)).trans hw0.symm) ht
  exact congrArg Prod.snd he

end
end HomogeneousRanders
