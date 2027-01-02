import HomogeneousRanders.AbstractActualQuotientCurveSmoothTransport
import HomogeneousRanders.ActualQuotientLengthDistance

/-! Intrinsic piecewise C¹ paths of the original arbitrary atlas.
They are defined using actual chart readings, rather than
quotient representatives. Covering lift and the proved local
smooth/metric identifications give equal length-value sets
with the genuine sphere quotient. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff
universe u v w
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
  {I : Type v} (A : AbstractSmoothFinslerAtlas n M I)

structure AbstractAtlasPiecewisePath (x y : M) where
  path : Path x y
  count : ℕ
  partition : Fin (count+2)→ℝ
  partitionStart : partition 0=0
  partitionEnd : partition (Fin.last (count+1))=1
  partitionStrict : StrictMono partition
  smoothRead : ∀ k : Fin (count+1),∀ i : I,∀ t,
    t∈Icc (partition k.castSucc) (partition k.succ)→path.extend t∈(A.chart i).source→
    ContDiffWithinAt ℝ 1 (fun r=>A.chart i (path.extend r)) (Icc (partition k.castSucc) (partition k.succ)) t

def abstractAtlasPathSpeed {x y : M} (c : AbstractAtlasPiecewisePath A x y) (t : ℝ) : ℝ :=
  let i := Classical.choose (A.cover (c.path.extend t))
  A.norm i (A.chart i (c.path.extend t)) (deriv (fun r=>A.chart i (c.path.extend r)) t)

def abstractAtlasPathLength {x y : M} (c : AbstractAtlasPiecewisePath A x y) : ℝ :=
  ∫ t in (0:ℝ)..1,abstractAtlasPathSpeed A c t

def abstractAtlasLengthValues (x y : M) : Set ℝ :=
  {d | ∃ c : AbstractAtlasPiecewisePath A x y,d=abstractAtlasPathLength A c}

def abstractAtlasForwardDistance (x y : M) : ℝ := sInf (abstractAtlasLengthValues A x y)

set_option linter.unusedSectionVars false in
theorem abstractAtlasPathPartitionBounds {x y : M} (c : AbstractAtlasPiecewisePath A x y)
    (k : Fin (c.count+2)) : c.partition k∈Icc (0:ℝ) 1 :=
  ⟨by rw [←c.partitionStart];exact c.partitionStrict.monotone (Fin.zero_le k),
   by rw [←c.partitionEnd];exact c.partitionStrict.monotone (Fin.le_last k)⟩

variable {E : Type w} [TopologicalSpace E] [T2Space E] [SimplyConnectedSpace E]
  (p : E→M) (hp : IsCoveringMap p)
local notation "hLocal" => abstractCoveringLocalHomeomorph hp
local notation "B" => abstractPullbackFinslerAtlas A p hLocal
variable (D : AbstractRoundAtlasDiffeomorphism (abstractPullbackFinslerAtlas A p (abstractCoveringLocalHomeomorph hp)))
local notation "F" => abstractActualRoundSphereMetric B D
local notation "Γ" => abstractActualNormalizedDeckAction A p hp D
variable (Q : ActualSphereQuotient (abstractActualNormalizedDeckAction A p hp D)≃ₜ M)
  (hQ : ∀ x : RoundSphereType n,Q (actualOrbitProjection (abstractActualNormalizedDeckAction A p hp D) x)=p (D.base.symm x))

set_option linter.unusedSectionVars false in
include hQ in
theorem abstractActualQuotientPathExtendOver [CompactSpace (RoundSphereType n)]
    {x y : ActualSphereQuotient Γ} (P : Path x y) (a : RoundSphereType n)
    (L : CoverPathLift (actualOrbitProjection Γ) P a) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    Q (P.extend t)=p (D.base.symm (L.path.extend t)) := by
  rw [L.path.extend_extends ht,P.extend_extends ht,←hQ,L.over]

def abstractActualQuotientPathDown [CompactSpace (RoundSphereType n)]
    {x y : ActualSphereQuotient Γ} (c : ActualQuotientChartCurve Γ x y) :
    AbstractAtlasPiecewisePath A (Q x) (Q y) := by
  let P := c.path.map Q.continuous
  let a := Classical.choose (actualOrbitProjectionSurjective Γ x)
  let ha := Classical.choose_spec (actualOrbitProjectionSurjective Γ x)
  have hfin := abstractActualNormalizedDeckFinite A p hp D
  have hfree := abstractActualNormalizedDeckFree A p hp D
  let L := actualQuotientTopologicalLift Γ hfin hfree c a ha
  let l := actualQuotientSmoothLift Γ hfin hfree c a F (abstractActualNormalizedDeckSmooth A p hp D) L
  have hOver : ∀ t∈Icc (0:ℝ) 1,P.extend t=p (D.base.symm (L.path.extend t)) := by
    intro t ht
    let k : Set.Icc (0:ℝ) 1 := ⟨t,ht⟩
    rw [P.extend_extends ht]
    change Q (c.path k)=_
    rw [←c.path.extend_extends ht]
    exact abstractActualQuotientPathExtendOver A p hp D Q hQ c.path a L t ht
  refine ⟨P,c.count,c.partition,c.partitionStart,c.partitionEnd,c.partitionStrict,?_⟩
  intro k i t ht hi
  let U := Icc (c.partition k.castSucc) (c.partition k.succ)
  have hU : U⊆Icc (0:ℝ) 1 := fun r hr=>⟨(actualQuotientPartitionBounds c k.castSucc).1.trans hr.1,
    hr.2.trans (actualQuotientPartitionBounds c k.succ).2⟩
  have he : ∀ᶠ r in nhdsWithin t U,P.extend r=p (D.base.symm (L.path.extend r)) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hOver r (hU hr)
  have hc := abstractActualQuotientCurveSmoothWithinIff A p hp D L.path.extend P.extend U t ht
    L.path.continuous_extend.continuousWithinAt he (hOver t (hU ht)) i hi
  exact hc.1 (l.differentiablePieces k t ht)

def abstractActualAtlasPathUp [CompactSpace (RoundSphereType n)]
    {x y : ActualSphereQuotient Γ} (c : AbstractAtlasPiecewisePath A (Q x) (Q y)) :
    ActualQuotientChartCurve Γ x y := by
  let P : Path x y :=
    { toFun:=fun t=>Q.symm (c.path t)
      continuous_toFun:=Q.symm.continuous.comp c.path.continuous
      source':=by rw [c.path.source,Q.symm_apply_apply]
      target':=by rw [c.path.target,Q.symm_apply_apply] }
  let a := Classical.choose (actualOrbitProjectionSurjective Γ x)
  let ha := Classical.choose_spec (actualOrbitProjectionSurjective Γ x)
  have hfin := abstractActualNormalizedDeckFinite A p hp D
  have hfree := abstractActualNormalizedDeckFree A p hp D
  let L := coveringChosenLift (actualFiniteOrbitCovering Γ hfin hfree) P
    ⟨a,mem_singleton_iff.mpr ha⟩
  have hOver : ∀ t∈Icc (0:ℝ) 1,c.path.extend t=p (D.base.symm (L.path.extend t)) := by
    intro t ht
    let k : Set.Icc (0:ℝ) 1 := ⟨t,ht⟩
    have h := abstractActualQuotientPathExtendOver A p hp D Q hQ P a L t ht
    rw [P.extend_extends ht] at h
    change Q (Q.symm (c.path k))=_ at h
    rw [Q.apply_symm_apply,←c.path.extend_extends ht] at h
    exact h
  refine ⟨P,c.count,c.partition,c.partitionStart,c.partitionEnd,c.partitionStrict,
    fun _ t=>(L.path.extend t).val,fun _ t _=>(L.path.extend t).property,?_,?_⟩
  · intro k t ht
    let U := Icc (c.partition k.castSucc) (c.partition k.succ)
    have hU : U⊆Icc (0:ℝ) 1 := fun r hr=>⟨(abstractAtlasPathPartitionBounds A c k.castSucc).1.trans hr.1,
      hr.2.trans (abstractAtlasPathPartitionBounds A c k.succ).2⟩
    have he : ∀ᶠ r in nhdsWithin t U,c.path.extend r=p (D.base.symm (L.path.extend r)) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact hOver r (hU hr)
    obtain ⟨i,hi⟩ := A.cover (c.path.extend t)
    exact (abstractActualQuotientCurveSmoothWithinIff A p hp D L.path.extend c.path.extend U t ht
      L.path.continuous_extend.continuousWithinAt he (hOver t (hU ht)) i hi).2 (c.smoothRead k i t ht hi)
  · intro k t ht
    let r : Set.Icc (0:ℝ) 1 := ⟨t,⟨(abstractAtlasPathPartitionBounds A c k.castSucc).1.trans ht.1,
      ht.2.trans (abstractAtlasPathPartitionBounds A c k.succ).2⟩⟩
    change actualOrbitProjection Γ (L.path.extend t)=P.extend t
    have hr : t∈Icc (0:ℝ) 1 := r.property
    rw [L.path.extend_extends hr,P.extend_extends hr]
    exact L.over r

end
end HomogeneousRanders
