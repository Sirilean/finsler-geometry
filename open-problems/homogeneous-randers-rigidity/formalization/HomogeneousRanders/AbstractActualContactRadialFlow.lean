import HomogeneousRanders.AbstractActualContactShellFiniteSupport
import HomogeneousRanders.AbstractActualFlowGlobalSmooth

/-! Actual radial extension of the unit geodesic flow on the slit.
The radius does not advance its clock: (u,r) maps to (G_t u,r).
Every valid chart representative is smooth in its true coordinates,
and the exact inverse uses the negative-time unit flow. -/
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

def abstractActualContactRadialFlow (t : ℝ) (z : S) : S := (G.flow t z.1,z.2)

theorem abstractActualContactRadialFlowContinuous (t : ℝ) :
    Continuous (abstractActualContactRadialFlow A G t) :=
  (continuous_iff_continuousAt.mpr (fun z=>(abstractActualFlowGlobalC1 A G t z).1)
    |>.comp continuous_fst).prodMk continuous_snd

set_option linter.unusedSectionVars false in
theorem abstractActualContactRadialFlowInverse (t : ℝ) (z : S) :
    abstractActualContactRadialFlow A G (-t) (abstractActualContactRadialFlow A G t z)=z := by
  apply Prod.ext
  · change G.flow (-t) (G.flow t z.1)=z.1
    rw [←G.groupLaw,neg_add_cancel,G.initial]
  · rfl

set_option linter.unusedSectionVars false in
theorem abstractActualContactRadialFlowShell (t : ℝ) (z : S) :
    abstractActualContactRadialFlow A G t z∈abstractContactShellLocus A↔z∈abstractContactShellLocus A := Iff.rfl

def abstractActualContactChartFlow (fallback : AbstractManifoldUnitState A) (i j : I) (t : ℝ) :
    ChartPhase n→ChartPhase n :=
  abstractContactSlitChartRead A j∘abstractActualContactRadialFlow A G t∘
    abstractContactSlitChartWrite A i fallback

theorem abstractActualContactChartFlowSmooth (fallback : AbstractManifoldUnitState A)
    (i j : I) (t : ℝ) (z : ChartPhase n) (hz : z∈abstractChartSlit A i)
    (hj : abstractActualContactRadialFlow A G t (abstractContactSlitChartWrite A i fallback z)∈
      abstractContactSlitChartImage A j) :
    ContDiffAt ℝ ∞ (abstractActualContactChartFlow A G fallback i j t) z := by
  let c := abstractActualVariableNormalizedState A i fallback
  let x := c z
  have hi : abstractUnitStateBase A x∈(A.chart i).source := by
    rw [(abstractActualVariableNormalizedStateCoordinate A i fallback z hz).1]
    exact (A.chart i).map_target hz.1
  have h := abstractActualFlowGlobalSmooth A G t x
  obtain ⟨H,hH,hEq⟩ := h.2 i j hi hj.1
  have hc := abstractActualVariableNormalizedStateSmooth A i fallback z hz
  have hP : ContDiffAt ℝ ∞ (abstractStatePhaseCoordinates A j ∘ (G.flow t) ∘ c) z :=
    (hH.comp z hc.2).congr_of_eventuallyEq (hc.1.eventually hEq)
  have hR := A.normSlitSmooth i z.1 z.2 hz.1 hz.2
  change ContDiffAt ℝ ∞ (fun w=>
    (abstractStatePosition A j (G.flow t (c w)),A.norm i w.1 w.2 • abstractStateVelocity A j (G.flow t (c w)))) z
  exact (contDiffAt_fst.comp z hP).prodMk (hR.smul (contDiffAt_snd.comp z hP))

set_option linter.unusedVariables false in
theorem abstractActualContactChartFlowWrite (fallback : AbstractManifoldUnitState A)
    (i j : I) (t : ℝ) (z : ChartPhase n) (hz : z∈abstractChartSlit A i)
    (hj : abstractActualContactRadialFlow A G t (abstractContactSlitChartWrite A i fallback z)∈
      abstractContactSlitChartImage A j) :
    abstractActualContactChartFlow A G fallback i j t z∈abstractChartSlit A j ∧
    abstractContactSlitChartWrite A j fallback (abstractActualContactChartFlow A G fallback i j t z)=
      abstractActualContactRadialFlow A G t (abstractContactSlitChartWrite A i fallback z) :=
  ⟨abstractContactSlitChartReadSlit A j _ hj,abstractContactSlitChartWriteRead A j fallback _ hj⟩

theorem abstractActualContactChartFlowInverse (fallback : AbstractManifoldUnitState A)
    (i j : I) (t : ℝ) (z : ChartPhase n) (hz : z∈abstractChartSlit A i)
    (hj : abstractActualContactRadialFlow A G t (abstractContactSlitChartWrite A i fallback z)∈
      abstractContactSlitChartImage A j) :
    abstractActualContactChartFlow A G fallback j i (-t)
      (abstractActualContactChartFlow A G fallback i j t z)=z := by
  change abstractContactSlitChartRead A i
    (abstractActualContactRadialFlow A G (-t)
      (abstractContactSlitChartWrite A j fallback
        (abstractContactSlitChartRead A j (abstractActualContactRadialFlow A G t
          (abstractContactSlitChartWrite A i fallback z)))))=z
  rw [abstractContactSlitChartWriteRead A j fallback _ hj,
    abstractActualContactRadialFlowInverse A G t,
    abstractContactSlitChartReadWrite A i fallback z hz]

theorem abstractActualContactChartFlowInjective (fallback : AbstractManifoldUnitState A)
    (i j : I) (t : ℝ) (V : Set (ChartPhase n))
    (hV : ∀ z∈V,z∈abstractChartSlit A i ∧
      abstractActualContactRadialFlow A G t (abstractContactSlitChartWrite A i fallback z)∈
        abstractContactSlitChartImage A j) :
    InjOn (abstractActualContactChartFlow A G fallback i j t) V := by
  intro x hx y hy he
  rw [←abstractActualContactChartFlowInverse A G fallback i j t x (hV x hx).1 (hV x hx).2,
    ←abstractActualContactChartFlowInverse A G fallback i j t y (hV y hy).1 (hV y hy).2,he]

end
end HomogeneousRanders
