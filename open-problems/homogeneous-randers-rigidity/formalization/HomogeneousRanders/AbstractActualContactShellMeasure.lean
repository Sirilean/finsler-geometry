import HomogeneousRanders.AbstractActualContactSlitCharts

/-! Actual global shell measure: finite disjoint base patches,
true slit chart densities, and measurable chart pushforwards.
The chart write need not have any regularity off its actual
slit chart, so it is pushed from that measurable subtype. -/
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
local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

def abstractContactShellLocus : Set S := {z | z.2∈Icc (1:ℝ) 2}

set_option linter.unusedSectionVars false in
theorem abstractContactShellLocusMeasurable : MeasurableSet (abstractContactShellLocus A) :=
  (show Measurable (fun z : S=>z.2) from
    (show Continuous (fun z : S=>z.2) from continuous_snd).measurable) measurableSet_Icc

theorem abstractContactSlitPreimageMeasurable
    (i : I) (fallback : AbstractManifoldUnitState A) (V : Set S) (hV : MeasurableSet V) :
    MeasurableSet (abstractChartSlit A i ∩ abstractContactSlitChartWrite A i fallback ⁻¹' V) := by
  let U := abstractChartSlit A i
  let W := abstractContactSlitChartWrite A i fallback
  have hW : Measurable (U.restrict W) :=
    (abstractContactSlitChartWriteMeasurable A i fallback)
  have he : U ∩ W ⁻¹' V=Subtype.val '' ((U.restrict W) ⁻¹' V) := by
    ext z
    constructor
    · intro hz;exact ⟨⟨z,hz.1⟩,hz.2,rfl⟩
    · rintro ⟨u,hu,rfl⟩;exact ⟨u.property,hu⟩
  rw [he]
  exact (MeasurableEmbedding.subtype_coe (abstractChartSlitOpen A i).measurableSet).measurableSet_image.mpr (hW hV)

variable (C : AbstractContactFiniteCharts A) (fallback : AbstractManifoldUnitState A)

def abstractContactShellPiece (k : Fin C.count) : Set S :=
  abstractContactShellLocus A ∩ (abstractContactRadialBase A) ⁻¹' abstractContactBasePiece A C k

theorem abstractContactShellPieceMeasurable (k : Fin C.count) :
    MeasurableSet (abstractContactShellPiece A C k) :=
  (abstractContactShellLocusMeasurable A).inter
    ((abstractContactRadialBaseContinuous A).measurable (abstractContactBasePieceMeasurable A C k))

theorem abstractContactShellPieceImage (k : Fin C.count) :
    abstractContactShellPiece A C k⊆abstractContactSlitChartImage A (C.index k) := by
  intro z hz
  exact ⟨abstractContactBaseOpen_subset A C k hz.2.1,by linarith [hz.1.1]⟩

theorem abstractContactShellPieceDisjoint :
    Pairwise (Disjoint on (abstractContactShellPiece A C)) := by
  intro k l hkl
  rw [Function.onFun,Set.disjoint_left]
  intro z hz hz'
  exact (Set.disjoint_left.mp (abstractContactBasePieceDisjoint A C hkl)) hz.2 hz'.2

theorem abstractContactShellPieceUnion :
    ⋃ k : Fin C.count,abstractContactShellPiece A C k=abstractContactShellLocus A := by
  ext z
  constructor
  · intro hz;obtain ⟨k,hk⟩ := mem_iUnion.mp hz;exact hk.1
  · intro hz
    obtain ⟨k,hk⟩ := abstractContactBasePieceCover A C (abstractContactRadialBase A z)
    exact mem_iUnion.mpr ⟨k,hz,hk⟩

def abstractContactShellChartDomain (k : Fin C.count) : Set (ChartPhase n) :=
  abstractChartSlit A (C.index k) ∩
    abstractContactSlitChartWrite A (C.index k) fallback ⁻¹' abstractContactShellPiece A C k

theorem abstractContactShellChartDomainMeasurable (k : Fin C.count) :
    MeasurableSet (abstractContactShellChartDomain A C fallback k) :=
  abstractContactSlitPreimageMeasurable A (C.index k) fallback _ (abstractContactShellPieceMeasurable A C k)

def abstractContactShellChartMeasure (k : Fin C.count) : Measure S :=
  let U := abstractChartSlit A (C.index k)
  let W := U.restrict (abstractContactSlitChartWrite A (C.index k) fallback)
  Measure.map W (Measure.comap Subtype.val
    (((volume : Measure (ChartPhase n)).withDensity (abstractChartContactDensity A (C.index k))).restrict
      (abstractContactShellChartDomain A C fallback k)))

def abstractActualContactShellMeasure : Measure S :=
  ∑ k : Fin C.count,abstractContactShellChartMeasure A C fallback k

theorem abstractContactShellChartMeasureApply (k : Fin C.count) (V : Set S) (hV : MeasurableSet V) :
    abstractContactShellChartMeasure A C fallback k V=
      ∫⁻ z in abstractContactShellChartDomain A C fallback k ∩
        (abstractContactSlitChartWrite A (C.index k) fallback ⁻¹' V),
        abstractChartContactDensity A (C.index k) z := by
  let U := abstractChartSlit A (C.index k)
  let W := abstractContactSlitChartWrite A (C.index k) fallback
  let H := abstractContactShellChartDomain A C fallback k
  let P := U∩W ⁻¹' V
  have hU := (abstractChartSlitOpen A (C.index k)).measurableSet
  have hW : Measurable (U.restrict W) := abstractContactSlitChartWriteMeasurable A (C.index k) fallback
  have hP : MeasurableSet P := abstractContactSlitPreimageMeasurable A (C.index k) fallback V hV
  have hH := abstractContactShellChartDomainMeasurable A C fallback k
  have hEq : Subtype.val '' ((U.restrict W) ⁻¹' V)=P := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩;exact ⟨u.property,hu⟩
    · intro hz;exact ⟨⟨z,hz.1⟩,hz.2,rfl⟩
  have hInter : P ∩ H=H∩W ⁻¹' V := by
    ext z
    constructor
    · rintro ⟨hz,hh⟩;exact ⟨hh,hz.2⟩
    · rintro ⟨hh,hz⟩;exact ⟨⟨hh.1,hz⟩,hh⟩
  unfold abstractContactShellChartMeasure
  rw [Measure.map_apply hW hV,(MeasurableEmbedding.subtype_coe hU).comap_apply,hEq,
    Measure.restrict_apply hP,withDensity_apply _ (hP.inter hH),hInter]

theorem abstractActualContactShellMeasureApply (V : Set S) (hV : MeasurableSet V) :
    abstractActualContactShellMeasure A C fallback V=
      ∑ k : Fin C.count,∫⁻ z in abstractContactShellChartDomain A C fallback k ∩
        (abstractContactSlitChartWrite A (C.index k) fallback ⁻¹' V),abstractChartContactDensity A (C.index k) z := by
  unfold abstractActualContactShellMeasure
  rw [Measure.finset_sum_apply]
  exact Finset.sum_congr rfl (fun k _=>abstractContactShellChartMeasureApply A C fallback k V hV)

theorem abstractActualContactShellMeasureSupported :
    abstractActualContactShellMeasure A C fallback (abstractContactShellLocus A)ᶜ=0 := by
  rw [abstractActualContactShellMeasureApply A C fallback _ (abstractContactShellLocusMeasurable A).compl]
  apply Finset.sum_eq_zero
  intro k _
  have he : abstractContactShellChartDomain A C fallback k ∩
      (abstractContactSlitChartWrite A (C.index k) fallback ⁻¹' (abstractContactShellLocus A)ᶜ)=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact hz.2 hz.1.2.1
  rw [he,setLIntegral_empty]

end
end HomogeneousRanders
