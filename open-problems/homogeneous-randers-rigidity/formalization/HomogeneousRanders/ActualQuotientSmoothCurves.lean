import HomogeneousRanders.ActualOrbitSmoothSheets
import HomogeneousRanders.ActualOrbitHomogeneity
import HomogeneousRanders.ActualPiecewiseSphereLength

/-! The smooth local model of a free finite quotient is its genuine
sphere sheet. A chart-piece curve is a path in the actual quotient
with a finite partition and a C¹ coordinate representative on each
closed piece. These representatives can lie in different sheets;
they are not a global lift. The following construction uses the
covering path theorem to obtain a global genuine piecewise C¹ lift. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Topology unitInterval
open scoped ContDiff
variable {n : ℕ}

structure ActualQuotientChartCurve
    (Γ : ActualHomeomorphGroup (RoundSphereType n))
    (q r : ActualSphereQuotient Γ) where
  path : Path q r
  count : ℕ
  partition : Fin (count+2) → ℝ
  partitionStart : partition 0=0
  partitionEnd : partition (Fin.last (count+1))=1
  partitionStrict : StrictMono partition
  rep : Fin (count+1) → ℝ → Vec (Fin (n+1))
  repOnSphere : ∀ i t, t∈Icc (partition i.castSucc) (partition i.succ) →
    OnSphere (rep i t)
  repSmooth : ∀ i,ContDiffOn ℝ 1 (rep i) (Icc (partition i.castSucc) (partition i.succ))
  repOver : ∀ i t (ht : t∈Icc (partition i.castSucc) (partition i.succ)),
    actualOrbitProjection Γ ⟨rep i t,repOnSphere i t ht⟩=path.extend t

theorem actualQuotientPartitionBounds
    {Γ : ActualHomeomorphGroup (RoundSphereType n)} {q r : ActualSphereQuotient Γ}
    (c : ActualQuotientChartCurve Γ q r) (i : Fin (c.count+2)) :
    c.partition i∈Icc (0:ℝ) 1 :=
  ⟨by rw [←c.partitionStart]; exact c.partitionStrict.monotone (Fin.zero_le i),
   by rw [←c.partitionEnd]; exact c.partitionStrict.monotone (Fin.le_last i)⟩

theorem actualQuotientPartitionLT
    {Γ : ActualHomeomorphGroup (RoundSphereType n)} {q r : ActualSphereQuotient Γ}
    (c : ActualQuotientChartCurve Γ q r) (i : Fin (c.count+1)) :
    c.partition i.castSucc<c.partition i.succ :=
  c.partitionStrict (by exact_mod_cast Nat.lt_succ_self i.val)

section Lift
variable (Γ : ActualHomeomorphGroup (RoundSphereType n))
  (hfin : Γ.carrier.Finite)
  (hfree : ∀ g∈Γ.carrier,g≠Homeomorph.refl (RoundSphereType n) → ∀ x,g x≠x)
  {q r : ActualSphereQuotient Γ} (c : ActualQuotientChartCurve Γ q r)
  (a : RoundSphereType n) (ha : actualOrbitProjection Γ a=q)

def actualQuotientTopologicalLift [CompactSpace (RoundSphereType n)] :
    CoverPathLift (actualOrbitProjection Γ) c.path a :=
  coveringChosenLift (actualFiniteOrbitCovering Γ hfin hfree) c.path
    ⟨a,mem_singleton_iff.mpr ha⟩

include hfin hfree in
/-- A continuous actual lift equals one translate of the local chart
representative on the entire closed partition interval. The fibre
orbit property provides the translate at the first point; covering
path uniqueness propagates that equality over the whole interval. -/
theorem actualQuotientLiftPiece [CompactSpace (RoundSphereType n)]
    (L : CoverPathLift (actualOrbitProjection Γ) c.path a)
    (i : Fin (c.count+1)) :
    ∃ g∈Γ.carrier, ∀ t (ht : t∈Icc (c.partition i.castSucc) (c.partition i.succ)),
      L.path.extend t=g ⟨c.rep i t,c.repOnSphere i t ht⟩ := by
  let u := c.partition i.castSucc
  let v := c.partition i.succ
  have huv : u<v := actualQuotientPartitionLT c i
  have hu := actualQuotientPartitionBounds c i.castSucc
  have hv := actualQuotientPartitionBounds c i.succ
  have hinterval : Icc u v⊆Icc (0:ℝ) 1 := fun t ht =>
    ⟨hu.1.trans ht.1,ht.2.trans hv.2⟩
  have hproj : ∀ t∈Icc u v,actualOrbitProjection Γ (L.path.extend t)=c.path.extend t := by
    intro t ht
    let k : I := ⟨t,hinterval ht⟩
    rw [L.path.extend_extends (hinterval ht),c.path.extend_extends (hinterval ht)]
    exact L.over k
  let x₀ : RoundSphereType n := ⟨c.rep i u,c.repOnSphere i u ⟨le_rfl,huv.le⟩⟩
  have h0 : actualOrbitProjection Γ x₀=actualOrbitProjection Γ (L.path.extend u) :=
    (c.repOver i u ⟨le_rfl,huv.le⟩).trans (hproj u ⟨le_rfl,huv.le⟩).symm
  obtain ⟨g,hg,hgx⟩ := (actualOrbitProjectionFiber Γ _ _).mp h0
  have htime : ∀ s : I,u+(v-u)*(s:ℝ)∈Icc u v := by
    intro s
    constructor
    · nlinarith [s.property.1,mul_nonneg (sub_nonneg.mpr huv.le) s.property.1]
    · nlinarith [mul_nonneg (sub_nonneg.mpr huv.le) (sub_nonneg.mpr s.property.2)]
  let R : I → RoundSphereType n := fun s =>
    ⟨c.rep i (u+(v-u)*(s:ℝ)),c.repOnSphere i _ (htime s)⟩
  have hR : Continuous R := by
    apply Continuous.subtype_mk
    exact (c.repSmooth i).continuousOn.comp_continuous (by fun_prop) htime
  let L' : I → RoundSphereType n := topologicalSubpath L.path u v
  have hL' : Continuous L' := (topologicalSubpath L.path u v).continuous
  have hover : ∀ s,actualOrbitProjection Γ (L' s)=actualOrbitProjection Γ (g (R s)) := by
    intro s
    have hG := (actualOrbitProjectionFiber Γ (R s) (g (R s))).mpr ⟨g,hg,rfl⟩
    exact (hproj _ (htime s)).trans ((c.repOver i _ (htime s)).symm.trans hG)
  have hfirst : L' 0=g (R 0) := by
    change L.path.extend (u+(v-u)*0)=g (R 0)
    simp only [mul_zero,add_zero]
    have he : R 0=x₀ := by apply Subtype.ext; simp [R,x₀]
    rw [he,hgx]
  have heq : L' = g ∘ R := (actualFiniteOrbitCovering Γ hfin hfree).eq_of_comp_eq
    hL' (g.continuous.comp hR) (funext hover) 0 hfirst
  refine ⟨g,hg,?_⟩
  intro t ht
  have hfrac : (t-u)/(v-u)∈Icc (0:ℝ) 1 := by
    exact ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr huv.le),
      (div_le_one (sub_pos.mpr huv)).mpr (by linarith [ht.2])⟩
  let s : I := ⟨(t-u)/(v-u),hfrac⟩
  have hs : u+(v-u)*(s:ℝ)=t := by
    dsimp [s]
    field_simp [ne_of_gt (sub_pos.mpr huv)]
    ring
  have h := congrFun heq s
  change L.path.extend (u+(v-u)*(s:ℝ))=g (R s) at h
  rw [hs] at h
  have hR' : R s=⟨c.rep i t,c.repOnSphere i t ht⟩ := by
    apply Subtype.ext
    change c.rep i (u+(v-u)*(s:ℝ))=c.rep i t
    rw [hs]
  rwa [hR'] at h

def actualQuotientSmoothLift [CompactSpace (RoundSphereType n)]
    (F : SphereMetric (Fin (n+1))) (hsmooth : ActualSmoothSphereAction F Γ)
    (L : CoverPathLift (actualOrbitProjection Γ) c.path a) :
    PiecewiseCurve a.val L.endpoint.val where
  γ := fun t => (L.path.extend t).val
  start := by rw [L.path.extend_zero]
  finish := by rw [L.path.extend_one]
  staysOnSphere := fun t _ => (L.path.extend t).property
  continuous := (continuous_subtype_val.comp L.path.continuous_extend).continuousOn
  partitionCount := c.count
  partition := c.partition
  partitionStart := c.partitionStart
  partitionEnd := c.partitionEnd
  partitionStrict := c.partitionStrict
  differentiablePieces := fun i => by
    obtain ⟨g,hg,hEq⟩ := actualQuotientLiftPiece Γ hfin hfree c a L i
    obtain ⟨D,hD,hrep⟩ := hsmooth g hg
    have hC := (D.smoothF.of_le (by simp : (1:WithTop ℕ∞)≤∞)).comp_contDiffOn (c.repSmooth i)
    apply hC.congr
    intro t ht
    change (L.path.extend t).val=D.f (c.rep i t)
    rw [hEq t ht,hrep]

end Lift

end
end HomogeneousRanders
