import HomogeneousRanders.AbstractActualContactFiniteCharts

/-! The genuine slit tangent chart is identified with unit state
and positive radial coordinate. Keeping the radial coordinate
separate makes a compact shell [1,2] and its normalization
transparent. Chart write/read are inverse on their actual open
domains and the transition is the original tangent transition. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)

abbrev AbstractContactRadialState := AbstractManifoldUnitState A×ℝ
local notation "S" => AbstractContactRadialState A
local instance : MeasurableSpace S := borel S
local instance : BorelSpace S := ⟨rfl⟩
local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

def abstractContactRadialBase (z : S) : M := abstractUnitStateBase A z.1

set_option linter.unusedSectionVars false in
theorem abstractContactRadialBaseContinuous : Continuous (abstractContactRadialBase A) :=
  (abstractUnitStateBaseContinuous A).comp continuous_fst

def abstractContactSlitChartWrite (i : I) (fallback : AbstractManifoldUnitState A)
    (z : ChartPhase n) : S :=
  (abstractActualVariableNormalizedState A i fallback z,A.norm i z.1 z.2)

def abstractContactSlitChartRead (i : I) (z : S) : ChartPhase n :=
  (abstractStatePosition A i z.1,z.2 • abstractStateVelocity A i z.1)

def abstractContactSlitChartImage (i : I) : Set S :=
  {z | abstractContactRadialBase A z∈(A.chart i).source ∧ 0<z.2}

theorem abstractContactSlitChartImageOpen (i : I) : IsOpen (abstractContactSlitChartImage A i) :=
  ((A.chart i).open_source.preimage (abstractContactRadialBaseContinuous A)).inter
    (isOpen_lt continuous_const continuous_snd)

theorem abstractContactSlitChartWriteBase (i : I) (fallback : AbstractManifoldUnitState A)
    (z : ChartPhase n) (hz : z∈abstractChartSlit A i) :
    abstractContactRadialBase A (abstractContactSlitChartWrite A i fallback z)=(A.chart i).symm z.1 :=
  (abstractActualVariableNormalizedStateCoordinate A i fallback z hz).1

theorem abstractContactSlitChartWriteImage (i : I) (fallback : AbstractManifoldUnitState A)
    (z : ChartPhase n) (hz : z∈abstractChartSlit A i) :
    abstractContactSlitChartWrite A i fallback z∈abstractContactSlitChartImage A i := by
  exact ⟨by rw [abstractContactSlitChartWriteBase A i fallback z hz];exact (A.chart i).map_target hz.1,
    A.normPositive i z.1 z.2 hz.1 hz.2⟩

theorem abstractContactSlitChartReadSlit (i : I) (z : S)
    (hz : z∈abstractContactSlitChartImage A i) :
    abstractContactSlitChartRead A i z∈abstractChartSlit A i :=
  ⟨(abstractUnitStateSlit A i z.1 hz.1).1,
    smul_ne_zero hz.2.ne' (abstractUnitStateSlit A i z.1 hz.1).2⟩

theorem abstractContactSlitChartReadWrite (i : I) (fallback : AbstractManifoldUnitState A)
    (z : ChartPhase n) (hz : z∈abstractChartSlit A i) :
    abstractContactSlitChartRead A i (abstractContactSlitChartWrite A i fallback z)=z := by
  have h := (abstractActualVariableNormalizedStateCoordinate A i fallback z hz).2
  have hq := congrArg Prod.fst h
  have hv := congrArg Prod.snd h
  apply Prod.ext
  · exact hq
  · change A.norm i z.1 z.2 • abstractStateVelocity A i (abstractActualVariableNormalizedState A i fallback z)=z.2
    change abstractStateVelocity A i (abstractActualVariableNormalizedState A i fallback z)=(A.norm i z.1 z.2)⁻¹ • z.2 at hv
    rw [hv,smul_smul,mul_inv_cancel₀ (A.normPositive i z.1 z.2 hz.1 hz.2).ne',one_smul]

theorem abstractContactSlitChartWriteRead (i : I) (fallback : AbstractManifoldUnitState A)
    (z : S) (hz : z∈abstractContactSlitChartImage A i) :
    abstractContactSlitChartWrite A i fallback (abstractContactSlitChartRead A i z)=z := by
  let q := abstractStatePosition A i z.1
  let v := abstractStateVelocity A i z.1
  let r := z.2
  have hv := abstractUnitStateSlit A i z.1 hz.1
  have hN := abstractAtlasUnitCoordinateNorm A i z.1 hz.1
  have hp : A.norm i q (r • v)=r := by
    rw [A.normHomogeneous i q v r hv.1 hz.2,hN,mul_one]
  have hRead := abstractContactSlitChartReadSlit A i z hz
  have h := abstractActualVariableNormalizedStateCoordinate A i fallback
    (abstractContactSlitChartRead A i z) hRead
  apply Prod.ext
  · apply abstractUnitStateChartCoordinatesUnique A i
    · change abstractUnitStateBase A (abstractActualVariableNormalizedState A i fallback (abstractContactSlitChartRead A i z))∈(A.chart i).source
      rw [h.1]
      exact (A.chart i).map_target hv.1
    · exact hz.1
    · exact congrArg Prod.fst h.2
    · have he := congrArg Prod.snd h.2
      change abstractStateVelocity A i (abstractActualVariableNormalizedState A i fallback
        (abstractContactSlitChartRead A i z))=(A.norm i q (r • v))⁻¹ • (r • v) at he
      rwa [hp,smul_smul,inv_mul_cancel₀ hz.2.ne',one_smul] at he
  · exact hp

theorem abstractContactSlitChartWriteContinuousAt (i : I) (fallback : AbstractManifoldUnitState A)
    (z : ChartPhase n) (hz : z∈abstractChartSlit A i) :
    ContinuousAt (abstractContactSlitChartWrite A i fallback) z :=
  (abstractActualVariableNormalizedStateSmooth A i fallback z hz).1.prodMk
    (A.normSlitSmooth i z.1 z.2 hz.1 hz.2).continuousAt

/-- Measurability on a set means measurability of the map restricted
to its subtype. This is the original intended notion used by the shell
measure construction; the pinned Mathlib has no name MeasurableOn. -/
abbrev MeasurableOn {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X→Y) (s : Set X) : Prop := Measurable (s.restrict f)

theorem abstractContactSlitChartWriteMeasurable (i : I) (fallback : AbstractManifoldUnitState A) :
    MeasurableOn (abstractContactSlitChartWrite A i fallback) (abstractChartSlit A i) :=
  (continuousOn_iff_continuous_restrict.1 (fun z hz=>(abstractContactSlitChartWriteContinuousAt A i fallback z hz).continuousWithinAt : ContinuousOn
    (abstractContactSlitChartWrite A i fallback) (abstractChartSlit A i))).measurable

theorem abstractContactSlitChartReadContinuousAt (i : I) (z : S)
    (hz : z∈abstractContactSlitChartImage A i) :
    ContinuousAt (abstractContactSlitChartRead A i) z := by
  have h := (abstractStatePhaseCoordinatesContinuousAt A i z.1 hz.1).comp continuous_fst.continuousAt
  exact h.fst.prodMk (continuous_snd.continuousAt.smul h.snd)

theorem abstractContactSlitChartReadMeasurable (i : I) :
    MeasurableOn (abstractContactSlitChartRead A i) (abstractContactSlitChartImage A i) :=
  (continuousOn_iff_continuous_restrict.1 (fun z hz=>(abstractContactSlitChartReadContinuousAt A i z hz).continuousWithinAt : ContinuousOn
    (abstractContactSlitChartRead A i) (abstractContactSlitChartImage A i))).measurable

theorem abstractContactSlitChartTransition (i j : I) (fallback : AbstractManifoldUnitState A)
    (z : ChartPhase n) (hz : z∈abstractChartSlit A i)
    (hj : (A.chart i).symm z.1∈(A.chart j).source) :
    abstractContactSlitChartRead A j (abstractContactSlitChartWrite A i fallback z)=
      abstractTangentPhaseTransition A i j z := by
  let u := abstractActualVariableNormalizedState A i fallback z
  let r := A.norm i z.1 z.2
  have hbase := (abstractActualVariableNormalizedStateCoordinate A i fallback z hz).1
  have hi : abstractUnitStateBase A u∈(A.chart i).source := by
    rw [hbase];exact (A.chart i).map_target hz.1
  have hj' : abstractUnitStateBase A u∈(A.chart j).source := by rwa [hbase]
  have hPhase := (abstractActualVariableNormalizedStateCoordinate A i fallback z hz).2
  have h := abstractStatePhaseTransition A i j u hi hj'
  rw [hPhase] at h
  apply Prod.ext
  · have hq := congrArg Prod.fst h
    change abstractStatePosition A j u=abstractChartTransition A i j z.1 at hq
    exact hq
  · have hv := congrArg Prod.snd h
    change abstractStateVelocity A j u=fderiv ℝ (abstractChartTransition A i j) z.1 (r⁻¹ • z.2) at hv
    change r • abstractStateVelocity A j u=fderiv ℝ (abstractChartTransition A i j) z.1 z.2
    rw [hv,map_smul,smul_smul,mul_inv_cancel₀ (A.normPositive i z.1 z.2 hz.1 hz.2).ne',one_smul]

end
end HomogeneousRanders
