import HomogeneousRanders.AbstractActualContactChartCovariance
import HomogeneousRanders.AbstractActualCompactUnitBundle

/-! A finite atlas of genuine compact coordinate patches on any
compact actual Finsler manifold. Each chart's assigned open ball
has compact closure contained in the original chart target.
The first-index pieces form an actual disjoint measurable
partition of the base; no atlas chart is assumed global. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)

structure AbstractContactFiniteCharts where
  count : ℕ
  index : Fin count→I
  center : Fin count→Vec (Fin n)
  radius : Fin count→ℝ
  positive : ∀ k,0<radius k
  closedInside : ∀ k,Metric.closedBall (center k) (radius k)⊆(A.chart (index k)).target
  covers : ∀ x : M,∃ k : Fin count,x∈(A.chart (index k)).symm '' Metric.ball (center k) (radius k)

set_option linter.unusedSectionVars false in
theorem abstractContactFiniteChartsExists [CompactSpace M] : Nonempty (AbstractContactFiniteCharts A) := by
  classical
  have hLocal : ∀ x : M,∃ i : I,∃ r>0,x∈(A.chart i).source ∧
      Metric.closedBall (A.chart i x) r⊆(A.chart i).target := by
    intro x
    obtain ⟨i,hi⟩ := A.cover x
    obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp ((A.chart i).open_target.mem_nhds ((A.chart i).map_source hi))
    exact ⟨i,δ/2,by positivity,hi,fun z hz=>hδsub (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (by linarith)))⟩
  choose i r hr hx hsub using hLocal
  let U := fun x : M=>(A.chart (i x)).symm '' Metric.ball (A.chart (i x) x) (r x)
  have hUo : ∀ x,IsOpen (U x) := fun x=>
    (A.chart (i x)).symm.isOpen_image_of_subset_source Metric.isOpen_ball
      (fun z hz=>hsub x (Metric.ball_subset_closedBall hz))
  have hUx : ∀ x,x∈U x := fun x=>⟨A.chart (i x) x,Metric.mem_ball_self (hr x),(A.chart (i x)).left_inv (hx x)⟩
  obtain ⟨S,hS⟩ := (isCompact_univ : IsCompact (univ:Set M)).elim_finite_subcover U hUo
    (fun x _=>mem_iUnion.mpr ⟨x,hUx x⟩)
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  refine ⟨⟨Fintype.card S,fun k=>i (e.symm k).val,
    fun k=>A.chart (i (e.symm k).val) (e.symm k).val,fun k=>r (e.symm k).val,
    fun k=>hr (e.symm k).val,fun k=>hsub (e.symm k).val,?_⟩⟩
  intro x
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hS (mem_univ x))
  refine ⟨e ⟨y,hy⟩,?_⟩
  simpa only [e.symm_apply_apply] using hxy

variable (C : AbstractContactFiniteCharts A)
local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

def abstractContactBaseOpen (k : Fin C.count) : Set M :=
  (A.chart (C.index k)).symm '' Metric.ball (C.center k) (C.radius k)

def abstractContactBaseCompact (k : Fin C.count) : Set M :=
  (A.chart (C.index k)).symm '' Metric.closedBall (C.center k) (C.radius k)

set_option linter.unusedSectionVars false in
theorem abstractContactBaseOpen_isOpen (k : Fin C.count) :
    IsOpen (abstractContactBaseOpen A C k) :=
  (A.chart (C.index k)).symm.isOpen_image_of_subset_source Metric.isOpen_ball
    (fun _ hz=>C.closedInside k (Metric.ball_subset_closedBall hz))

set_option linter.unusedSectionVars false in
theorem abstractContactBaseOpen_subset (k : Fin C.count) :
    abstractContactBaseOpen A C k⊆(A.chart (C.index k)).source := by
  rintro x ⟨q,hq,rfl⟩
  exact (A.chart (C.index k)).map_target (C.closedInside k (Metric.ball_subset_closedBall hq))

set_option linter.unusedSectionVars false in
theorem abstractContactBaseCompact_isCompact (k : Fin C.count) :
    IsCompact (abstractContactBaseCompact A C k) :=
  (isCompact_closedBall _ _).image_of_continuousOn
    ((A.chart (C.index k)).continuousOn_invFun.mono (C.closedInside k))

def abstractContactBasePiece (k : Fin C.count) : Set M :=
  abstractContactBaseOpen A C k \ ⋃ l : Fin C.count,⋃ _ : l<k,abstractContactBaseOpen A C l

theorem abstractContactBasePieceMeasurable (k : Fin C.count) :
    MeasurableSet (abstractContactBasePiece A C k) :=
  (abstractContactBaseOpen_isOpen A C k).measurableSet.diff
    (MeasurableSet.iUnion (fun l=>MeasurableSet.iUnion (fun _=>(abstractContactBaseOpen_isOpen A C l).measurableSet)))

set_option linter.unusedSectionVars false in
theorem abstractContactBasePieceDisjoint :
    Pairwise (Disjoint on (abstractContactBasePiece A C)) := by
  intro k l hkl
  rw [Function.onFun,Set.disjoint_left]
  intro x hx hy
  rcases lt_trichotomy k l with h|h|h
  · exact hy.2 (mem_iUnion₂.mpr ⟨k,h,hx.1⟩)
  · exact hkl h
  · exact hx.2 (mem_iUnion₂.mpr ⟨l,h,hy.1⟩)

set_option linter.unusedSectionVars false in
theorem abstractContactBasePieceCover (x : M) : ∃ k : Fin C.count,x∈abstractContactBasePiece A C k := by
  classical
  let P : Finset (Fin C.count) := Finset.univ.filter (fun k=>x∈abstractContactBaseOpen A C k)
  have hP : P.Nonempty := by
    obtain ⟨k,hk⟩ := C.covers x
    exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  let k := P.min' hP
  have hk := (Finset.mem_filter.mp (Finset.min'_mem P hP)).2
  refine ⟨k,hk,?_⟩
  rintro h
  obtain ⟨l,hl,hxl⟩ := mem_iUnion₂.mp h
  exact (not_le_of_gt hl) (Finset.min'_le P l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxl⟩))

end
end HomogeneousRanders
