import HomogeneousRanders.ActualContactChartCovariance

/-! Exact registration of the smooth one-form exterior derivative
against the explicit chart mixed/Hessian block readout. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators

theorem actualChartHilbertCLMRead {n : ℕ} (L : LocalL n) (z u : ChartPhase n) :
    actualChartHilbertCLM L z u=actualChartHilbert L z.1 z.2 u.1 u.2 := by
  unfold actualChartHilbertCLM actualChartHilbert localMomentum dot dY
  rw [ContinuousLinearMap.comp_apply]
  change fderiv ℝ (L z.1) z.2 u.1=_
  rw [derivativeCoordinateExpansion]
  apply Finset.sum_congr rfl
  intro i hi
  ring

set_option maxHeartbeats 400000 in
theorem actualChartHilbertDerivativeCLM {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n))
    (u w : ChartPhase n) (hq : q∈C.U) (hv : v≠0) :
    (fderiv ℝ (actualChartHilbertCLM (chartEnergy F C)) (q,v) u) w=
      actualChartHilbertDerivative (chartEnergy F C) q v u.1 u.2 w.1 w.2 := by
  have evalLine (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (A : E → E →L[ℝ] ℝ) (x b c : E) (g : ℝ → E) (hg : HasDerivAt g b 0)
      (hx : g 0 = x) (hA : DifferentiableAt ℝ A x) :
      HasDerivAt (fun t => A (g t) c) ((fderiv ℝ A x b) c) 0 := by
    have hD : HasFDerivAt A (fderiv ℝ A x) (g 0) := by rw [hx];exact hA.hasFDerivAt
    have h := (hD.comp_hasDerivAt 0 hg).clm_apply (hasDerivAt_const (0:ℝ) c)
    simpa only [Function.comp_apply, map_zero, add_zero] using h
  let α := actualChartHilbertCLM (chartEnergy F C)
  have h := evalLine (ChartPhase n) α (q,v) u w (fun t => (q+t • u.1,v+t • u.2))
    ((affineHasDerivAt q u.1 0).prodMk (affineHasDerivAt v u.2 0)) (by simp)
    ((actualChartHilbertCLMSmooth F C q v hq hv).differentiableAt (by simp))
  have h' := actualChartHilbertDerivativeReadout F C q v u.1 u.2 w.1 w.2 hq hv
  have he : (fun t : ℝ => α (q+t • u.1,v+t • u.2) w) =
      (fun t : ℝ => actualChartHilbert (chartEnergy F C) (q+t • u.1) (v+t • u.2) w.1 w.2) :=
    funext fun t => actualChartHilbertCLMRead (chartEnergy F C) (q+t • u.1,v+t • u.2) w
  rw [he] at h
  exact h.unique h'

theorem actualChartExteriorReadout {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n))
    (u w : ChartPhase n) (hq : q∈C.U) (hv : v≠0) :
    actualOneFormExterior (actualChartHilbertCLM (chartEnergy F C)) (q,v) u w=
      actualChartContactTwoForm (chartEnergy F C) q v u.1 u.2 w.1 w.2 := by
  rw [actualOneFormExterior,actualChartContactTwoForm,
    actualChartHilbertDerivativeCLM F C q v u w hq hv,
    actualChartHilbertDerivativeCLM F C q v w u hq hv]

end
end HomogeneousRanders
