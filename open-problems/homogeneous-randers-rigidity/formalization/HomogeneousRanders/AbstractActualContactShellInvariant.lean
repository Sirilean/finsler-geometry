import HomogeneousRanders.AbstractActualContactFlowDensity

/-! The actual global shell measure is invariant under the
original geodesic flow with unchanged radial coordinate.
Refining both sides by actual disjoint source/target chart
pieces makes every pair a genuine chart diffeomorphism with
the proved Hilbert-derived density covariance. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
local notation "S" => AbstractContactRadialState A
local instance : MeasurableSpace S := borel S
local instance : BorelSpace S := ⟨rfl⟩
variable (C : AbstractContactFiniteCharts A) (fallback : AbstractManifoldUnitState A)
local notation "W" => abstractContactSlitChartWrite
local notation "R" => abstractContactSlitChartRead
local notation "P" => abstractContactShellPiece A C
local notation "H" => abstractContactShellChartDomain A C fallback

def abstractContactFlowSourcePiece (t : ℝ) (i j : Fin C.count) (V : Set S) : Set (ChartPhase n) :=
  H i ∩ (W A (C.index i) fallback ⁻¹' (abstractActualContactRadialFlow A G t ⁻¹' (V∩P j)))

def abstractContactFlowTargetPiece (t : ℝ) (i j : Fin C.count) (V : Set S) : Set (ChartPhase n) :=
  H j ∩ (W A (C.index j) fallback ⁻¹' (V∩(abstractActualContactRadialFlow A G (-t) ⁻¹' P i)))

theorem abstractContactFlowSourceMeasurable (t : ℝ) (i j : Fin C.count) (V : Set S)
    (hV : MeasurableSet V) : MeasurableSet (abstractContactFlowSourcePiece A G C fallback t i j V) := by
  have h := (abstractActualContactRadialFlowContinuous A G t).measurable
    (hV.inter (abstractContactShellPieceMeasurable A C j))
  have hW := abstractContactSlitPreimageMeasurable A (C.index i) fallback _ h
  have he : abstractContactFlowSourcePiece A G C fallback t i j V=
      H i ∩ (abstractChartSlit A (C.index i)∩
        W A (C.index i) fallback ⁻¹' (abstractActualContactRadialFlow A G t ⁻¹' (V∩P j))) := by
    ext z;constructor
    · intro hz;exact ⟨hz.1,hz.1.1,hz.2⟩
    · intro hz;exact ⟨hz.1,hz.2.2⟩
  rw [he]
  exact (abstractContactShellChartDomainMeasurable A C fallback i).inter hW

theorem abstractContactFlowTargetMeasurable (t : ℝ) (i j : Fin C.count) (V : Set S)
    (hV : MeasurableSet V) : MeasurableSet (abstractContactFlowTargetPiece A G C fallback t i j V) := by
  have h := hV.inter ((abstractActualContactRadialFlowContinuous A G (-t)).measurable
    (abstractContactShellPieceMeasurable A C i))
  have hW := abstractContactSlitPreimageMeasurable A (C.index j) fallback _ h
  have he : abstractContactFlowTargetPiece A G C fallback t i j V=
      H j ∩ (abstractChartSlit A (C.index j)∩
        W A (C.index j) fallback ⁻¹' (V∩(abstractActualContactRadialFlow A G (-t) ⁻¹' P i))) := by
    ext z;constructor
    · intro hz;exact ⟨hz.1,hz.1.1,hz.2⟩
    · intro hz;exact ⟨hz.1,hz.2.2⟩
  rw [he]
  exact (abstractContactShellChartDomainMeasurable A C fallback j).inter hW

theorem abstractContactFlowPieceSafe (t : ℝ) (i j : Fin C.count) (V : Set S) :
    ∀ z∈abstractContactFlowSourcePiece A G C fallback t i j V,
      z∈abstractChartSlit A (C.index i) ∧
      abstractActualContactRadialFlow A G t (W A (C.index i) fallback z)∈
        abstractContactSlitChartImage A (C.index j) := by
  intro z hz
  exact ⟨hz.1.1,abstractContactShellPieceImage A C j hz.2.2⟩

theorem abstractContactFlowPieceImage (t : ℝ) (i j : Fin C.count) (V : Set S) :
    abstractActualContactChartFlow A G fallback (C.index i) (C.index j) t ''
      abstractContactFlowSourcePiece A G C fallback t i j V=
        abstractContactFlowTargetPiece A G C fallback t i j V := by
  let L := abstractActualContactChartFlow A G fallback (C.index i) (C.index j) t
  let L' := abstractActualContactChartFlow A G fallback (C.index j) (C.index i) (-t)
  let T := abstractActualContactRadialFlow A G t
  let T' := abstractActualContactRadialFlow A G (-t)
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    have hS := abstractContactFlowPieceSafe A G C fallback t i j V z hz
    have hW := abstractActualContactChartFlowWrite A G fallback (C.index i) (C.index j) t z hS.1 hS.2
    change L z∈H j ∧ W A (C.index j) fallback (L z)∈V ∧
      T' (W A (C.index j) fallback (L z))∈P i
    have hEq : W A (C.index j) fallback (L z)=T (W A (C.index i) fallback z) := hW.2
    refine ⟨⟨hW.1,?_⟩,?_,?_⟩
    · change W A (C.index j) fallback (L z)∈P j
      rw [hEq]
      exact hz.2.2
    · rw [hEq]
      exact hz.2.1
    · rw [hEq]
      change abstractActualContactRadialFlow A G (-t) (abstractActualContactRadialFlow A G t
        (W A (C.index i) fallback z))∈P i
      rw [abstractActualContactRadialFlowInverse A G t]
      exact hz.1.2
  · intro hy
    have hSafe : y∈abstractChartSlit A (C.index j) ∧ T' (W A (C.index j) fallback y)∈
        abstractContactSlitChartImage A (C.index i) :=
      ⟨hy.1.1,abstractContactShellPieceImage A C i hy.2.2⟩
    have hW := abstractActualContactChartFlowWrite A G fallback (C.index j) (C.index i) (-t) y hSafe.1 hSafe.2
    refine ⟨L' y,?_,?_⟩
    · change L' y∈H i ∧ T (W A (C.index i) fallback (L' y))∈V ∧
        T (W A (C.index i) fallback (L' y))∈P j
      have hEq : W A (C.index i) fallback (L' y)=T' (W A (C.index j) fallback y) := hW.2
      have hInv : T (T' (W A (C.index j) fallback y))=W A (C.index j) fallback y := by
        simpa only [neg_neg] using abstractActualContactRadialFlowInverse A G (-t) (W A (C.index j) fallback y)
      refine ⟨⟨hW.1,?_⟩,?_,?_⟩
      · change W A (C.index i) fallback (L' y)∈P i
        rw [hEq]
        exact hy.2.2
      · rw [hEq,hInv]
        exact hy.2.1
      · rw [hEq,hInv]
        exact hy.1.2
    · have h := abstractActualContactChartFlowInverse A G fallback (C.index j) (C.index i) (-t) y hSafe.1 hSafe.2
      simpa only [neg_neg] using h

theorem abstractActualContactShellMeasurePreserving (t : ℝ) :
    MeasurePreserving (abstractActualContactRadialFlow A G t)
      (abstractActualContactShellMeasure A C fallback) (abstractActualContactShellMeasure A C fallback) := by
  classical
  let T := abstractActualContactRadialFlow A G t
  let T' := abstractActualContactRadialFlow A G (-t)
  let μ := abstractActualContactShellMeasure A C fallback
  have hT := (abstractActualContactRadialFlowContinuous A G t).measurable
  refine ⟨hT,?_⟩
  apply Measure.ext
  intro V hV
  rw [Measure.map_apply hT hV,abstractActualContactShellMeasureApply A C fallback _ (hT hV),
    abstractActualContactShellMeasureApply A C fallback _ hV]
  let X := fun i j=>abstractContactFlowSourcePiece A G C fallback t i j V
  let Y := fun i j=>abstractContactFlowTargetPiece A G C fallback t i j V
  have hX : ∀ i,H i ∩ W A (C.index i) fallback ⁻¹' (T ⁻¹' V)=
      ⋃ j∈(Finset.univ : Finset (Fin C.count)),X i j := by
    intro i
    ext z
    simp only [mem_iUnion,Finset.mem_univ]
    constructor
    · intro hz
      have hShell : T (W A (C.index i) fallback z)∈abstractContactShellLocus A := hz.1.2.1
      obtain ⟨j,hj⟩ := abstractContactBasePieceCover A C (abstractContactRadialBase A (T (W A (C.index i) fallback z)))
      exact ⟨j,trivial,hz.1,hz.2,hShell,hj⟩
    · rintro ⟨j,_,hj⟩;exact ⟨hj.1,hj.2.1⟩
  have hY : ∀ j,H j ∩ W A (C.index j) fallback ⁻¹' V=
      ⋃ i∈(Finset.univ : Finset (Fin C.count)),Y i j := by
    intro j
    ext z
    simp only [mem_iUnion,Finset.mem_univ]
    constructor
    · intro hz
      have hShell : T' (W A (C.index j) fallback z)∈abstractContactShellLocus A := hz.1.2.1
      obtain ⟨i,hi⟩ := abstractContactBasePieceCover A C (abstractContactRadialBase A (T' (W A (C.index j) fallback z)))
      exact ⟨i,trivial,hz.1,hz.2,hShell,hi⟩
    · rintro ⟨i,_,hi⟩;exact ⟨hi.1,hi.2.1⟩
  have hXd : ∀ i,(↑(Finset.univ : Finset (Fin C.count)):Set (Fin C.count)).PairwiseDisjoint (X i) := by
    intro i j hj k hk hjk
    exact Set.disjoint_left.mpr (fun z hz hw=>Set.disjoint_left.mp (abstractContactShellPieceDisjoint A C hjk) hz.2.2 hw.2.2)
  have hYd : ∀ j,(↑(Finset.univ : Finset (Fin C.count)):Set (Fin C.count)).PairwiseDisjoint (fun i=>Y i j) := by
    intro j i hi k hk hik
    exact Set.disjoint_left.mpr (fun z hz hw=>Set.disjoint_left.mp (abstractContactShellPieceDisjoint A C hik) hz.2.2 hw.2.2)
  change (∑ i : Fin C.count,∫⁻ z in H i ∩ W A (C.index i) fallback ⁻¹' (T ⁻¹' V),
      abstractChartContactDensity A (C.index i) z)=
    ∑ j : Fin C.count,∫⁻ z in H j ∩ W A (C.index j) fallback ⁻¹' V,
      abstractChartContactDensity A (C.index j) z
  have hLeft : (∑ i : Fin C.count, ∫⁻ z in H i ∩ W A (C.index i) fallback ⁻¹' (T ⁻¹' V),
      abstractChartContactDensity A (C.index i) z)=
      ∑ i : Fin C.count, ∑ j : Fin C.count, ∫⁻ z in X i j,abstractChartContactDensity A (C.index i) z := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hX i,lintegral_biUnion_finset (hXd i)
      (fun j _=>abstractContactFlowSourceMeasurable A G C fallback t i j V hV)]
  have hRight : (∑ j : Fin C.count, ∫⁻ z in H j ∩ W A (C.index j) fallback ⁻¹' V,
      abstractChartContactDensity A (C.index j) z)=
      ∑ j : Fin C.count, ∑ i : Fin C.count, ∫⁻ z in Y i j,abstractChartContactDensity A (C.index j) z := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hY j,lintegral_biUnion_finset (hYd j)
      (fun i _=>abstractContactFlowTargetMeasurable A G C fallback t i j V hV)]
  rw [hLeft,hRight,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  have hChange := abstractActualContactFlowMeasureTransfer A G fallback (C.index i) (C.index j) t
    (X i j) (abstractContactFlowSourceMeasurable A G C fallback t i j V hV)
    (abstractContactFlowPieceSafe A G C fallback t i j V)
  change (∫⁻ z in abstractActualContactChartFlow A G fallback (C.index i) (C.index j) t ''
      abstractContactFlowSourcePiece A G C fallback t i j V,abstractChartContactDensity A (C.index j) z)=
    ∫⁻ z in X i j,abstractChartContactDensity A (C.index i) z at hChange
  rw [abstractContactFlowPieceImage A G C fallback t i j V] at hChange
  exact hChange.symm

end
end HomogeneousRanders
