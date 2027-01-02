import HomogeneousRanders.AbstractActualContactShellMeasure

/-! The constructed global shell measure has exactly the actual
weighted Lebesgue measure in every original overlapping slit
chart, not merely in the chosen finite patches. Hence the
measure is independent of the finite compact cover and of the
order used to break overlaps. -/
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
local notation "W" => abstractContactSlitChartWrite
local notation "R" => abstractContactSlitChartRead
variable (fallback : AbstractManifoldUnitState A)

theorem abstractContactTransitionWrite (i j : I) (z : ChartPhase n)
    (hz : z∈abstractChartSlit A i) (hj : (A.chart i).symm z.1∈(A.chart j).source) :
    abstractTangentPhaseTransition A i j z∈abstractChartSlit A j ∧
      W A j fallback (abstractTangentPhaseTransition A i j z)=W A i fallback z := by
  have hI : W A i fallback z∈abstractContactSlitChartImage A j :=
    ⟨by rwa [abstractContactSlitChartWriteBase A i fallback z hz],A.normPositive i z.1 z.2 hz.1 hz.2⟩
  have h := abstractContactSlitChartTransition A i j fallback z hz hj
  rw [←h]
  exact ⟨abstractContactSlitChartReadSlit A j _ hI,abstractContactSlitChartWriteRead A j fallback _ hI⟩

include fallback in
theorem abstractContactTransitionInjective (i j : I) (V : Set (ChartPhase n))
    (hV : ∀ z∈V,z∈abstractChartSlit A i ∧ (A.chart i).symm z.1∈(A.chart j).source) :
    InjOn (abstractTangentPhaseTransition A i j) V := by
  intro x hx y hy hxy
  have hxW := (abstractContactTransitionWrite A fallback i j x (hV x hx).1 (hV x hx).2).2
  have hyW := (abstractContactTransitionWrite A fallback i j y (hV y hy).1 (hV y hy).2).2
  have he := hxW.symm.trans ((congrArg (W A j fallback) hxy).trans hyW)
  rw [←abstractContactSlitChartReadWrite A i fallback x (hV x hx).1,
    ←abstractContactSlitChartReadWrite A i fallback y (hV y hy).1,he]

theorem abstractContactChartTransitionPreimageImage (i j : I) (V : Set S)
    (hi : V⊆abstractContactSlitChartImage A i) (hj : V⊆abstractContactSlitChartImage A j) :
    abstractTangentPhaseTransition A i j '' (abstractChartSlit A i ∩ W A i fallback ⁻¹' V)=
      abstractChartSlit A j ∩ W A j fallback ⁻¹' V := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    have hbase : (A.chart i).symm w.1∈(A.chart j).source := by
      rw [←abstractContactSlitChartWriteBase A i fallback w hw.1]
      exact (hj hw.2).1
    obtain ⟨hS,hW⟩ := abstractContactTransitionWrite A fallback i j w hw.1 hbase
    exact ⟨hS,by change W A j fallback (abstractTangentPhaseTransition A i j w)∈V; rw [hW]; exact hw.2⟩
  · intro hz
    let z₀ := W A j fallback z
    let w := R A i z₀
    have hI := hi hz.2
    have hw := abstractContactSlitChartReadSlit A i z₀ hI
    have hwW : W A i fallback w=z₀ := abstractContactSlitChartWriteRead A i fallback z₀ hI
    have hbase : (A.chart i).symm w.1∈(A.chart j).source := by
      rw [←abstractContactSlitChartWriteBase A i fallback w hw,hwW]
      exact (hj hz.2).1
    refine ⟨w,⟨hw,?_⟩,?_⟩
    · change W A i fallback w∈V
      rw [hwW]
      exact hz.2
    · rw [←abstractContactSlitChartTransition A i j fallback w hw hbase,hwW]
      exact abstractContactSlitChartReadWrite A j fallback z hz.1

variable (C : AbstractContactFiniteCharts A)

theorem abstractContactShellMeasureLocal (i : I) (V : Set S) (hV : MeasurableSet V)
    (hShell : V⊆abstractContactShellLocus A) (hChart : V⊆abstractContactSlitChartImage A i) :
    abstractActualContactShellMeasure A C fallback V=
      ∫⁻ z in abstractChartSlit A i ∩ W A i fallback ⁻¹' V,abstractChartContactDensity A i z := by
  classical
  let P := abstractChartSlit A i ∩ W A i fallback ⁻¹' V
  let T := fun k : Fin C.count=>V∩abstractContactShellPiece A C k
  let X := fun k : Fin C.count=>abstractChartSlit A i ∩ W A i fallback ⁻¹' T k
  have hT : ∀ k,MeasurableSet (T k) := fun k=>hV.inter (abstractContactShellPieceMeasurable A C k)
  have hX : ∀ k,MeasurableSet (X k) := fun k=>abstractContactSlitPreimageMeasurable A i fallback _ (hT k)
  have hXd : (↑(Finset.univ : Finset (Fin C.count)):Set (Fin C.count)).PairwiseDisjoint X := by
    intro k hk l hl hkl
    exact Set.disjoint_left.mpr (fun z hz hz'=>Set.disjoint_left.mp (abstractContactShellPieceDisjoint A C hkl)
      hz.2.2 hz'.2.2)
  have hUnion : P=⋃ k∈(Finset.univ : Finset (Fin C.count)),X k := by
    ext z
    simp only [mem_iUnion,Finset.mem_univ]
    constructor
    · intro hz
      have hS := hShell hz.2
      have h := abstractContactBasePieceCover A C (abstractContactRadialBase A (W A i fallback z))
      obtain ⟨k,hk⟩ := h
      exact ⟨k,trivial,hz.1,hz.2,hS,hk⟩
    · rintro ⟨k,_,hk⟩
      exact ⟨hk.1,hk.2.1⟩
  rw [abstractActualContactShellMeasureApply A C fallback V hV]
  change _=∫⁻ z in P,abstractChartContactDensity A i z
  rw [hUnion,lintegral_biUnion_finset hXd (fun k _=>hX k)]
  apply Finset.sum_congr rfl
  intro k hk
  let j := C.index k
  let Y := abstractChartSlit A j ∩ W A j fallback ⁻¹' T k
  have hY : MeasurableSet Y := abstractContactSlitPreimageMeasurable A j fallback _ (hT k)
  have hYeq : abstractContactShellChartDomain A C fallback k ∩ W A j fallback ⁻¹' V=Y := by
    ext z;constructor
    · intro hz;exact ⟨hz.1.1,hz.2,hz.1.2⟩
    · intro hz;exact ⟨⟨hz.1,hz.2.2⟩,hz.2.1⟩
  have hj : T k⊆abstractContactSlitChartImage A j :=
    fun z hz=>abstractContactShellPieceImage A C k hz.2
  have hi : T k⊆abstractContactSlitChartImage A i := fun z hz=>hChart hz.1
  have hSafe : ∀ z∈Y,z.1∈(A.chart j).target ∧ (A.chart j).symm z.1∈(A.chart i).source ∧ z.2≠0 := by
    intro z hz
    refine ⟨hz.1.1,?_,hz.1.2⟩
    rw [←abstractContactSlitChartWriteBase A j fallback z hz.1]
    exact (hi hz.2).1
  have hInj := abstractContactTransitionInjective A fallback j i Y
    (fun z hz=>⟨hz.1,(hSafe z hz).2.1⟩)
  have hChange := abstractChartContactMeasureTransfer A j i Y hY hInj hSafe
  rw [abstractContactChartTransitionPreimageImage A fallback j i (T k) hj hi] at hChange
  rw [hYeq]
  exact hChange.symm

end
end HomogeneousRanders
