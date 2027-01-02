import HomogeneousRanders.AbstractActualContactShellGluing

/-! The actual assembled shell measure is finite and has positive
mass over every nonempty open unit-state set. Compactness bounds
the actual Hessian determinant on each chart's compact shell;
strict convexity gives strictly positive local density. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
local notation "S" => AbstractContactRadialState A
local instance : MeasurableSpace S := borel S
local instance : BorelSpace S := ⟨rfl⟩
local instance : MeasurableSpace (AbstractManifoldUnitState A) := borel _
local instance : BorelSpace (AbstractManifoldUnitState A) := ⟨rfl⟩
variable (C : AbstractContactFiniteCharts A) (fallback : AbstractManifoldUnitState A)

set_option linter.unusedSectionVars false in
theorem abstractContactChartDensityContinuous (i : I) (z : ChartPhase n) (hz : z∈abstractChartSlit A i) :
    ContinuousAt (fun w : ChartPhase n=>|(gMatrix (abstractAtlasEnergy A i) w.1 w.2).det|) z :=
  (smoothMatrixDet (fun w : ChartPhase n=>gMatrix (abstractAtlasEnergy A i) w.1 w.2) z
    (localGMatrixEntriesSmooth _ z.1 z.2 (abstractAtlasEnergySmooth A i z.1 z.2 hz.1 hz.2))).continuousAt.abs

def abstractContactCompactRadialPatch (k : Fin C.count) : Set S :=
  ((abstractUnitStateBase A) ⁻¹' abstractContactBaseCompact A C k) ×ˢ Icc (1:ℝ) 2

theorem abstractContactCompactRadialPatchCompact (hn : 1≤n) (k : Fin C.count) :
    IsCompact (abstractContactCompactRadialPatch A C k) :=
  (abstractActualCompactUnitPatch A hn (C.index k) _ (isCompact_closedBall _ _) (C.closedInside k)).prod isCompact_Icc

set_option linter.unusedSectionVars false in
theorem abstractContactCompactRadialPatchSlit (k : Fin C.count) :
    abstractContactCompactRadialPatch A C k⊆abstractContactSlitChartImage A (C.index k) := by
  rintro z ⟨hz,hr⟩
  obtain ⟨q,hq,he⟩ := hz
  exact ⟨by rw [abstractContactRadialBase,←he];exact (A.chart (C.index k)).map_target (C.closedInside k hq),
    by linarith [hr.1]⟩

def abstractContactCompactPhasePatch (k : Fin C.count) : Set (ChartPhase n) :=
  abstractContactSlitChartRead A (C.index k) '' abstractContactCompactRadialPatch A C k

theorem abstractContactCompactPhasePatchCompact (hn : 1≤n) (k : Fin C.count) :
    IsCompact (abstractContactCompactPhasePatch A C k) :=
  (abstractContactCompactRadialPatchCompact A C hn k).image_of_continuousOn
    (fun z hz=>(abstractContactSlitChartReadContinuousAt A (C.index k) z
      (abstractContactCompactRadialPatchSlit A C k hz)).continuousWithinAt)

theorem abstractContactCompactPhasePatchSlit (k : Fin C.count) :
    abstractContactCompactPhasePatch A C k⊆abstractChartSlit A (C.index k) := by
  rintro z ⟨w,hw,rfl⟩
  exact abstractContactSlitChartReadSlit A (C.index k) w (abstractContactCompactRadialPatchSlit A C k hw)

theorem abstractContactShellChartDomainCompactSubset (k : Fin C.count) :
    abstractContactShellChartDomain A C fallback k⊆abstractContactCompactPhasePatch A C k := by
  intro z hz
  let w := abstractContactSlitChartWrite A (C.index k) fallback z
  have hw : w∈abstractContactCompactRadialPatch A C k := by
    refine ⟨?_,hz.2.1⟩
    obtain ⟨q,hq,he⟩ := hz.2.2.1
    exact ⟨q,Metric.ball_subset_closedBall hq,he⟩
  exact ⟨w,hw,abstractContactSlitChartReadWrite A (C.index k) fallback z hz.1⟩

theorem abstractContactShellChartDensityFinite (hn : 1≤n) (k : Fin C.count) :
    (∫⁻ z in abstractContactShellChartDomain A C fallback k,abstractChartContactDensity A (C.index k) z)<⊤ := by
  let K := abstractContactCompactPhasePatch A C k
  let ρ := fun z : ChartPhase n=>|(gMatrix (abstractAtlasEnergy A (C.index k)) z.1 z.2).det|
  have hK := abstractContactCompactPhasePatchCompact A C hn k
  have hρ : ContinuousOn ρ K := fun z hz=>(abstractContactChartDensityContinuous A (C.index k) z
    (abstractContactCompactPhasePatchSlit A C k hz)).continuousWithinAt
  obtain ⟨b,hb⟩ := hK.bddAbove_image hρ
  have hsub := abstractContactShellChartDomainCompactSubset A C fallback k
  have hle : (∫⁻ z in abstractContactShellChartDomain A C fallback k,abstractChartContactDensity A (C.index k) z)≤
      ENNReal.ofReal b*volume K := by
    calc
      _ ≤ ∫⁻ z in K,abstractChartContactDensity A (C.index k) z := lintegral_mono_set hsub
      _ ≤ ∫⁻ z in K,ENNReal.ofReal b := by
        apply setLIntegral_mono' hK.isClosed.measurableSet
        intro z hz
        exact ENNReal.ofReal_le_ofReal (hb ⟨z,hz,rfl⟩)
      _ = _ := by simp
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top)

theorem abstractActualContactShellMeasureFinite (hn : 1≤n) :
    abstractActualContactShellMeasure A C fallback univ<⊤ := by
  rw [abstractActualContactShellMeasureApply A C fallback univ MeasurableSet.univ]
  simp only [preimage_univ,inter_univ]
  exact ENNReal.sum_lt_top.mpr (fun k _=>abstractContactShellChartDensityFinite A C fallback hn k)

theorem abstractActualContactShellPositiveUnitOpen (U : Set (AbstractManifoldUnitState A))
    (hU : IsOpen U) (hNon : U.Nonempty) :
    0<abstractActualContactShellMeasure A C fallback (Prod.fst ⁻¹' U) := by
  obtain ⟨u,hu⟩ := hNon
  obtain ⟨i,hi⟩ := A.cover (abstractUnitStateBase A u)
  let a : S := (u,3/2)
  let V : Set S := (Prod.fst ⁻¹' U) ∩ (Prod.snd ⁻¹' Ioo (1:ℝ) 2) ∩
    abstractContactSlitChartImage A i
  have hV : IsOpen V := ((hU.preimage continuous_fst).inter (isOpen_Ioo.preimage continuous_snd)).inter
    (abstractContactSlitChartImageOpen A i)
  have ha : a∈V := ⟨⟨hu,by norm_num⟩,hi,by norm_num⟩
  have hShell : V⊆abstractContactShellLocus A := fun z hz=>Ioo_subset_Icc_self hz.1.2
  have hChart : V⊆abstractContactSlitChartImage A i := fun _ hz=>hz.2
  let w := abstractContactSlitChartRead A i a
  have hw := abstractContactSlitChartReadSlit A i a ha.2
  have hwW : abstractContactSlitChartWrite A i fallback w=a :=
    abstractContactSlitChartWriteRead A i fallback a ha.2
  let ρ := fun z : ChartPhase n=>|(gMatrix (abstractAtlasEnergy A i) z.1 z.2).det|
  let d := ρ w
  have hd : 0<d := abs_pos.mpr (abstractAtlasHessianDet A i w.1 w.2 hw.1 hw.2)
  have hW := abstractContactSlitChartWriteContinuousAt A i fallback w hw
  have hNear : ∀ᶠ z in nhds w,z∈abstractChartSlit A i ∧ abstractContactSlitChartWrite A i fallback z∈V ∧
      d/2<ρ z := by
    filter_upwards [(abstractChartSlitOpen A i).mem_nhds hw,
      hW.eventually (by rw [hwW];exact hV.mem_nhds ha),
      (abstractContactChartDensityContinuous A i w hw).eventually (isOpen_Ioi.mem_nhds (show d/2<d by linarith [hd]))] with z hz hzV hρ
    exact ⟨hz,hzV,hρ⟩
  obtain ⟨O,hO,hOpen,hwO⟩ := mem_nhds_iff.mp hNear
  have hVol : 0<(volume : Measure (ChartPhase n)) O :=
    pos_iff_ne_zero.mpr (IsOpen.measure_ne_zero volume hOpen ⟨w,hwO⟩)
  have hLow : ENNReal.ofReal (d/2)*volume O≤∫⁻ z in O,abstractChartContactDensity A i z := by
    rw [←setLIntegral_const (s:=O)]
    apply setLIntegral_mono' hOpen.measurableSet
    intro z hz
    exact ENNReal.ofReal_le_ofReal (hO hz).2.2.le
  have hm : (∫⁻ z in O,abstractChartContactDensity A i z)≤abstractActualContactShellMeasure A C fallback V := by
    rw [abstractContactShellMeasureLocal A fallback C i V hV.measurableSet hShell hChart]
    exact lintegral_mono_set (fun z hz=>⟨(hO hz).1,(hO hz).2.1⟩)
  have hPos := ((ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith [hd]))) (ne_of_gt hVol)).trans_le hLow).trans_le hm
  exact hPos.trans_le (measure_mono (fun z hz=>hz.1.1))

end
end HomogeneousRanders
