import HomogeneousRanders.AbstractActualContactShellInvariant
import HomogeneousRanders.AbstractActualUnitRicci

/-! The actual Liouville probability of any compact smooth
Finsler atlas, obtained from the genuine shell measure by radial
projection and normalization. It has full support and is
preserved by every actual geodesic flow time. The original
intrinsic Ricci trace is continuous and hence integrable. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ENNReal
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
local notation "S" => AbstractContactRadialState A
local notation "U" => AbstractManifoldUnitState A
local instance : MeasurableSpace S := borel S
local instance : BorelSpace S := ⟨rfl⟩
local instance : MeasurableSpace U := borel U
local instance : BorelSpace U := ⟨rfl⟩
def abstractContactUnitRawMeasure (C : AbstractContactFiniteCharts A) (fallback : AbstractManifoldUnitState A) : Measure U := by
  let μ : Measure S := abstractActualContactShellMeasure A C fallback
  exact @Measure.map S U (borel S) (borel U) (Prod.fst : S→U) μ

def abstractActualContactProbability (C : AbstractContactFiniteCharts A) (fallback : AbstractManifoldUnitState A) : Measure U := by
  let m : Measure U := abstractContactUnitRawMeasure A C fallback
  exact ((m univ)⁻¹ : ℝ≥0∞) • m

variable (C : AbstractContactFiniteCharts A) (fallback : AbstractManifoldUnitState A)

set_option linter.unusedSectionVars false in
theorem abstractContactUnitRawMeasureApply (V : Set U) (hV : MeasurableSet V) :
    abstractContactUnitRawMeasure A C fallback V=
      abstractActualContactShellMeasure A C fallback (Prod.fst ⁻¹' V) :=
  Measure.map_apply (show Continuous (Prod.fst : S→U) from continuous_fst).measurable hV

theorem abstractContactUnitRawMass (hn : 1≤n) :
    0<abstractContactUnitRawMeasure A C fallback univ∧abstractContactUnitRawMeasure A C fallback univ<⊤ := by
  rw [abstractContactUnitRawMeasureApply A C fallback univ MeasurableSet.univ]
  exact ⟨abstractActualContactShellPositiveUnitOpen A C fallback univ isOpen_univ ⟨fallback,mem_univ _⟩,
    (measure_mono (subset_univ _)).trans_lt (abstractActualContactShellMeasureFinite A C fallback hn)⟩

variable (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))

theorem abstractContactUnitRawMeasurePreserved (t : ℝ) :
    MeasurePreserving (G.flow t) (abstractContactUnitRawMeasure A C fallback)
      (abstractContactUnitRawMeasure A C fallback) := by
  have hT := abstractActualContactShellMeasurePreserving A G C fallback t
  have hG : Measurable (G.flow t) :=
    (continuous_iff_continuousAt.mpr (fun z : U=>(abstractActualFlowGlobalC1 A G t z).1)).measurable
  refine ⟨hG,?_⟩
  unfold abstractContactUnitRawMeasure
  have hF : Measurable (Prod.fst : S→U) :=
    (show Continuous (Prod.fst : S→U) from continuous_fst).measurable
  rw [Measure.map_map hG hF]
  have he : G.flow t∘(Prod.fst : S→U)=Prod.fst∘abstractActualContactRadialFlow A G t := rfl
  rw [he,←Measure.map_map hF hT.measurable,hT.map_eq]

theorem abstractActualContactProbabilityProperties [CompactSpace M]
    (hn : 2≤n) :
    let μ := abstractActualContactProbability A C fallback
    μ univ=1 ∧
      (∀ V : Set U,IsOpen V→V.Nonempty→μ V≠0) ∧
      (∀ t,MeasurePreserving (G.flow t) μ μ) ∧
      Integrable (abstractActualStateRicci A) μ := by
  let μ := abstractActualContactProbability A C fallback
  let m := abstractContactUnitRawMeasure A C fallback
  have hm := abstractContactUnitRawMass A C fallback (by omega : 1≤n)
  have hμ : μ univ=1 := by
    change (m univ)⁻¹*m univ=1
    exact ENNReal.inv_mul_cancel hm.1.ne' hm.2.ne
  have hfull : ∀ V : Set U,IsOpen V→V.Nonempty→μ V≠0 := by
    intro V hV hNon
    have hg : 0<m V := by
      rw [abstractContactUnitRawMeasureApply A C fallback V hV.measurableSet]
      exact abstractActualContactShellPositiveUnitOpen A C fallback V hV hNon
    change (m univ)⁻¹*m V≠0
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr hm.2.ne) hg.ne'
  have hp : ∀ t,MeasurePreserving (G.flow t) μ μ := by
    intro t
    have h := abstractContactUnitRawMeasurePreserved A C fallback G t
    refine ⟨h.measurable,?_⟩
    change Measure.map (G.flow t) (((m univ)⁻¹ : ℝ≥0∞) • m)=((m univ)⁻¹ : ℝ≥0∞) • m
    rw [Measure.map_smul]
    exact congrArg (fun ν : Measure U=>((m univ)⁻¹ : ℝ≥0∞) • ν) h.map_eq
  letI : IsFiniteMeasure μ := ⟨by rw [hμ];exact ENNReal.one_lt_top⟩
  letI : CompactSpace U := abstractActualCompactUnitBundle A (by omega)
  have hRic : Continuous (abstractActualStateRicci A) := abstractActualStateRicciContinuous A G
  obtain ⟨b,hb⟩ := (isCompact_univ : IsCompact (univ : Set U)).bddAbove_image hRic.norm.continuousOn
  have hI : Integrable (abstractActualStateRicci A) μ :=
    (integrable_const b).mono' hRic.aestronglyMeasurable
      (ae_of_all _ (fun z=>hb ⟨z,mem_univ z,rfl⟩))
  exact ⟨hμ,hfull,hp,hI⟩

theorem abstractActualContactProbabilityExists [CompactSpace M]
    (hn : 2≤n) (fallback : U) :
    ∃ μ : Measure U,μ univ=1 ∧
      (∀ V : Set U,IsOpen V→V.Nonempty→μ V≠0) ∧
      (∀ t,MeasurePreserving (G.flow t) μ μ) ∧ Integrable (abstractActualStateRicci A) μ := by
  obtain ⟨C⟩ := abstractContactFiniteChartsExists A
  exact ⟨abstractActualContactProbability A C fallback,
    abstractActualContactProbabilityProperties A C fallback G hn⟩

end
end HomogeneousRanders
