import HomogeneousRanders.ActualContactSlitFlowCovariance
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.MeasureTheory.Function.Jacobian

/-! Local weighted Lebesgue change of variables on the genuine slit
phase charts, with the absolute determinant pin corresponding to
the actual finite product basis. This is an exact measure identity
on measurable injective pieces, not yet the global glued measure. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set MeasureTheory
open scoped ContDiff BigOperators ENNReal

theorem actualPhaseLinearMatrixDet {n : ℕ}
    (A : ChartPhase n→L[ℝ]ChartPhase n) :
    (phaseLinearMatrix A).det=A.det := by
  classical
  let b := Pi.basisFun ℝ (Fin n)
  let B := b.prod b
  have hB : ∀ i : PhaseIndex n,B i=phaseBasis i := by
    intro i
    cases i <;> simp [B,b,phaseBasis] <;> funext j <;> simp [localBasis,Pi.single_apply]
  have hR : ∀ (u : ChartPhase n) (i : PhaseIndex n),B.repr u i=phaseComponent u i := by
    intro u i
    cases i <;> simp [B,b,phaseComponent]
  have he : LinearMap.toMatrix B B A.toLinearMap=phaseLinearMatrix A := by
    ext i j
    rw [LinearMap.toMatrix_apply,hB,hR]
    rfl
  rw [←he,LinearMap.det_toMatrix]

def actualChartSymplecticDensity {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (z : ChartPhase n) : ℝ≥0∞ :=
  ENNReal.ofReal |(gMatrix (chartEnergy F C) z.1 z.2).det|

theorem actualChartMeasureDensityTransfer {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C D : SphereChart ι n)
    (B : ChartPhase n→ChartPhase n) (U : Set (ChartPhase n))
    (hU : MeasurableSet U) (hB : InjOn B U)
    (hS : ∀ z∈U,DifferentiableAt ℝ B z)
    (hJ : ∀ z∈U,|(phaseLinearMatrix (fderiv ℝ B z)).det| *
      |(gMatrix (chartEnergy F D) (B z).1 (B z).2).det|=
        |(gMatrix (chartEnergy F C) z.1 z.2).det|) :
    (∫⁻ z in B '' U,actualChartSymplecticDensity F D z)=
      ∫⁻ z in U,actualChartSymplecticDensity F C z := by
  let μ := (volume : Measure (Fin n → ℝ))
  letI : Measure.IsAddHaarMeasure μ := (inferInstance : Measure.IsAddHaarMeasure (volume : Measure (Fin n → ℝ)))
  letI : Measure.IsAddHaarMeasure (volume : Measure (ChartPhase n)) :=
    (inferInstance : Measure.IsAddHaarMeasure (μ.prod μ))
  rw [MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure (ChartPhase n)) hU (fun z hz=>(hS z hz).hasFDerivAt.hasFDerivWithinAt)
    hB (actualChartSymplecticDensity F D)]
  apply setLIntegral_congr_fun hU
  intro z hz
  unfold actualChartSymplecticDensity
  dsimp only
  rw [←actualPhaseLinearMatrixDet,←ENNReal.ofReal_mul (abs_nonneg _),hJ z hz]

theorem actualContactChartTransitionMeasure {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C D : SphereChart ι n) (U : Set (ChartPhase n))
    (hU : MeasurableSet U) (hB : InjOn (actualPhaseTransition C D) U)
    (hS : ∀ z∈U,z.1∈C.U ∧ C.X z.1∈D.X '' D.U ∧ z.2≠0) :
    (∫⁻ z in (actualPhaseTransition C D) '' U,actualChartSymplecticDensity F D z)=
      ∫⁻ z in U,actualChartSymplecticDensity F C z := by
  apply actualChartMeasureDensityTransfer F C D _ U hU hB
  · intro z hz
    exact (actualPhaseTransitionSmooth C D z.1 z.2 (hS z hz).1
      (hS z hz).2.1).differentiableAt (by simp)
  · intro z hz
    exact actualChartPhaseDensityCovariance F C D z.1 z.2 (hS z hz).1
      (hS z hz).2.1 (hS z hz).2.2

theorem actualContactChartFlowMeasure {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (C D : SphereChart ι n) (t : ℝ)
    (U : Set (ChartPhase n)) (hU : MeasurableSet U)
    (hB : InjOn (actualContactChartSlitFlow P C D t) U)
    (hS : ∀ z∈U,z.1∈C.U ∧ z.2≠0 ∧
      (actualContactSlitFlow P t (actualContactChartWrite C z)).1∈D.X '' D.U) :
    (∫⁻ z in actualContactChartSlitFlow P C D t '' U,actualChartSymplecticDensity F D z)=
      ∫⁻ z in U,actualChartSymplecticDensity F C z := by
  apply actualChartMeasureDensityTransfer F C D _ U hU hB
  · intro z hz
    exact (actualContactChartSlitFlowSmooth P C D t z.1 z.2 (hS z hz).1
      (hS z hz).2.1 (hS z hz).2.2).differentiableAt (by simp)
  · intro z hz
    exact actualContactSlitFlowDensity P C D t z.1 z.2 (hS z hz).1
      (hS z hz).2.1 (hS z hz).2.2

end
end HomogeneousRanders
