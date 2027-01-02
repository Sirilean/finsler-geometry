import HomogeneousRanders.AbstractActualContactFlowHilbert

/-! The arbitrary-atlas Hilbert pullback differentiates to the
actual exterior two-form. Its determinant congruence gives the
true chart density change under the radial-extended unit flow,
and the ordinary Euclidean change-of-variables theorem gives
preservation of weighted Lebesgue measure on every valid piece. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
  (fallback : AbstractManifoldUnitState A)

theorem abstractActualContactFlowExterior
    (i j : I) (t : ℝ) (z u v : ChartPhase n) (hz : z∈abstractChartSlit A i)
    (hj : abstractActualContactRadialFlow A G t (abstractContactSlitChartWrite A i fallback z)∈
      abstractContactSlitChartImage A j) :
    let H := abstractActualContactChartFlow A G fallback i j t
    actualOneFormExterior (actualChartHilbertCLM (abstractAtlasEnergy A i)) z u v=
      actualOneFormExterior (actualChartHilbertCLM (abstractAtlasEnergy A j)) (H z)
        (fderiv ℝ H z u) (fderiv ℝ H z v) := by
  let H := abstractActualContactChartFlow A G fallback i j t
  let T := fun z=>abstractActualContactRadialFlow A G t (abstractContactSlitChartWrite A i fallback z)
  have hT : ContinuousAt T z :=
    (abstractActualContactRadialFlowContinuous A G t).continuousAt.comp
      (abstractContactSlitChartWriteContinuousAt A i fallback z hz)
  have hNear : ∀ᶠ w in nhds z,w∈abstractChartSlit A i∧T w∈abstractContactSlitChartImage A j := by
    filter_upwards [(abstractChartSlitOpen A i).mem_nhds hz,
      hT.eventually ((abstractContactSlitChartImageOpen A j).mem_nhds hj)] with w hw hw'
    exact ⟨hw,hw'⟩
  have hSlit := (abstractActualContactChartFlowWrite A G fallback i j t z hz hj).1
  exact actualOneFormExteriorPullback (actualChartHilbertCLM (abstractAtlasEnergy A i))
    (actualChartHilbertCLM (abstractAtlasEnergy A j)) H z u v
    ((abstractChartHilbertCLMSmooth A i z.1 z.2 hz.1 hz.2).differentiableAt (by simp))
    ((abstractChartHilbertCLMSmooth A j (H z).1 (H z).2 hSlit.1 hSlit.2).differentiableAt (by simp))
    (abstractActualContactChartFlowSmooth A G fallback i j t z hz hj) (fun a=>by
      filter_upwards [hNear] with w hw
      exact abstractActualContactChartFlowHilbert A G fallback i j t w a hw.1 hw.2)

theorem abstractActualContactFlowDensity
    (i j : I) (t : ℝ) (z : ChartPhase n) (hz : z∈abstractChartSlit A i)
    (hj : abstractActualContactRadialFlow A G t (abstractContactSlitChartWrite A i fallback z)∈
      abstractContactSlitChartImage A j) :
    let H := abstractActualContactChartFlow A G fallback i j t
    let L := phaseLinearMatrix (fderiv ℝ H z)
    |L.det| * |(gMatrix (abstractAtlasEnergy A j) (H z).1 (H z).2).det|=
      |(gMatrix (abstractAtlasEnergy A i) z.1 z.2).det| := by
  let H := abstractActualContactChartFlow A G fallback i j t
  let L := fderiv ℝ H z
  have hSlit := (abstractActualContactChartFlowWrite A G fallback i j t z hz hj).1
  have hform : ∀ u v,actualChartContactTwoForm (abstractAtlasEnergy A j) (H z).1 (H z).2
      (L u).1 (L u).2 (L v).1 (L v).2=
      actualChartContactTwoForm (abstractAtlasEnergy A i) z.1 z.2 u.1 u.2 v.1 v.2 := by
    intro u v
    have h := abstractActualContactFlowExterior A G fallback i j t z u v hz hj
    change actualOneFormExterior (actualChartHilbertCLM (abstractAtlasEnergy A i)) (z.1,z.2) u v=
      actualOneFormExterior (actualChartHilbertCLM (abstractAtlasEnergy A j)) ((H z).1,(H z).2) (L u) (L v) at h
    rw [abstractChartExteriorReadout A i z.1 z.2 u v hz.1 hz.2,
      abstractChartExteriorReadout A j (H z).1 (H z).2 (L u) (L v) hSlit.1 hSlit.2] at h
    exact h.symm
  exact actualSymplecticDensityChange (abstractAtlasEnergy A i) (abstractAtlasEnergy A j)
    z.1 z.2 (H z).1 (H z).2 (phaseLinearMatrix L) (actualPhaseJacobianCongruence _ _ _ _ _ _ L hform)

theorem abstractActualContactFlowMeasureTransfer
    (i j : I) (t : ℝ) (U : Set (ChartPhase n)) (hU : MeasurableSet U)
    (hSafe : ∀ z∈U,z∈abstractChartSlit A i ∧
      abstractActualContactRadialFlow A G t (abstractContactSlitChartWrite A i fallback z)∈
        abstractContactSlitChartImage A j) :
    (∫⁻ z in (abstractActualContactChartFlow A G fallback i j t) '' U,abstractChartContactDensity A j z)=
      ∫⁻ z in U,abstractChartContactDensity A i z := by
  letI : Measure.IsAddHaarMeasure (volume : Measure (Vec (Fin n))) :=
    isAddHaarMeasure_volume_pi (Fin n)
  letI : Measure.IsAddHaarMeasure (volume : Measure (ChartPhase n)) := by
    change Measure.IsAddHaarMeasure ((volume : Measure (Vec (Fin n))).prod
      (volume : Measure (Vec (Fin n))))
    infer_instance
  let H := abstractActualContactChartFlow A G fallback i j t
  have hD : ∀ z∈U,DifferentiableAt ℝ H z := fun z hz=>
    (abstractActualContactChartFlowSmooth A G fallback i j t z (hSafe z hz).1 (hSafe z hz).2).differentiableAt (by simp)
  have hInj := abstractActualContactChartFlowInjective A G fallback i j t U hSafe
  rw [MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure (ChartPhase n)) hU (fun z hz=>(hD z hz).hasFDerivAt.hasFDerivWithinAt) hInj
    (abstractChartContactDensity A j)]
  apply setLIntegral_congr_fun hU
  intro z hz
  unfold abstractChartContactDensity
  change ENNReal.ofReal |(fderiv ℝ H z).det| *
    ENNReal.ofReal |(gMatrix (abstractAtlasEnergy A j) (H z).1 (H z).2).det|=
    ENNReal.ofReal |(gMatrix (abstractAtlasEnergy A i) z.1 z.2).det|
  rw [←actualPhaseLinearMatrixDet,←ENNReal.ofReal_mul (abs_nonneg _)]
  exact congrArg ENNReal.ofReal
    (abstractActualContactFlowDensity A G fallback i j t z (hSafe z hz).1 (hSafe z hz).2)

end
end HomogeneousRanders
