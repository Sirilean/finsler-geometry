import HomogeneousRanders.AbstractCoverSmoothFinslerAtlas

/-! The unit tangent bundle of the genuine pulled-back Finsler
atlas is exactly the fibre product of the downstairs unit bundle
and the covering base. The identification is constructed at
the actual coordinate-state quotient level. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v w
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
  {E : Type w} [TopologicalSpace E] [T2Space E] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I) (p : E→M) (hLocal : IsLocalHomeomorph p)

local notation "B" => abstractPullbackFinslerAtlas A p hLocal

def abstractCoverLocalStateDown (z : AbstractLocalTangentState B) : AbstractLocalTangentState A :=
  ⟨z.1.i,(⟨z.2.1.val,abstractCoverAtlasChartTarget A p z.1 z.2.1.val z.2.1.property⟩,z.2.2)⟩

theorem abstractCoverLocalStateBase (z : AbstractLocalTangentState B) :
    abstractLocalStateBase A (abstractCoverLocalStateDown A p hLocal z)=p (abstractLocalStateBase B z) :=
  (abstractCoverAtlasChartBase A p z.1 z.2.1.val z.2.1.property).symm

theorem abstractCoverLocalStateRelation (z y : AbstractLocalTangentState B)
    (h : abstractLocalTangentRel B z y) :
    abstractLocalTangentRel A (abstractCoverLocalStateDown A p hLocal z)
      (abstractCoverLocalStateDown A p hLocal y) := by
  refine ⟨by rw [abstractCoverLocalStateBase,abstractCoverLocalStateBase,h.1],?_⟩
  have he := abstractCoverAtlasTransitionNear A p z.1 y.1 z.2.1.val z.2.1.property
    (abstractLocalStateInChart B z y h.1)
  change y.2.2=fderiv ℝ (abstractChartTransition A z.1.i y.1.i) z.2.1.val z.2.2
  rw [←he.fderiv_eq]
  exact h.2

def abstractCoverTangentDown : AbstractManifoldTangent B→AbstractManifoldTangent A :=
  Quotient.map (abstractCoverLocalStateDown A p hLocal) (abstractCoverLocalStateRelation A p hLocal)

theorem abstractCoverTangentDownBase (z : AbstractManifoldTangent B) :
    abstractTangentBase A (abstractCoverTangentDown A p hLocal z)=p (abstractTangentBase B z) := by
  obtain ⟨w,rfl⟩ := Quotient.exists_rep z
  exact abstractCoverLocalStateBase A p hLocal w

theorem abstractCoverTangentDownNorm (z : AbstractManifoldTangent B) :
    abstractTangentNorm A (abstractCoverTangentDown A p hLocal z)=abstractTangentNorm B z := by
  obtain ⟨w,rfl⟩ := Quotient.exists_rep z
  rfl

def abstractCoverUnitDown : AbstractManifoldUnitState B→AbstractManifoldUnitState A :=
  fun z=>⟨abstractCoverTangentDown A p hLocal z.val,
    (abstractCoverTangentDownNorm A p hLocal z.val).trans z.property⟩

def abstractCoverUnitFibreProduct : AbstractManifoldUnitState B→
    AbstractCoverPullbackState p (abstractUnitStateBase A) :=
  fun z=>⟨(abstractUnitStateBase B z,abstractCoverUnitDown A p hLocal z),
    (abstractCoverTangentDownBase A p hLocal z.val).symm⟩

theorem abstractCoverUnitFibreProductInjective :
    Injective (abstractCoverUnitFibreProduct A p hLocal) := by
  intro x y h
  have hb : abstractUnitStateBase B x=abstractUnitStateBase B y :=
    congrArg Prod.fst (congrArg Subtype.val h)
  have hd : abstractCoverTangentDown A p hLocal x.val=abstractCoverTangentDown A p hLocal y.val :=
    congrArg Subtype.val (congrArg Prod.snd (congrArg Subtype.val h))
  obtain ⟨w,hw⟩ := Quotient.exists_rep x.val
  obtain ⟨z,hz⟩ := Quotient.exists_rep y.val
  change abstractTangentBase B x.val=abstractTangentBase B y.val at hb
  rw [←hw,←hz] at hb hd
  have hdown := Quotient.exact hd
  have hup : abstractLocalTangentRel B w z := by
    refine ⟨hb,?_⟩
    have he := abstractCoverAtlasTransitionNear A p w.1 z.1 w.2.1.val w.2.1.property
      (abstractLocalStateInChart B w z hb)
    change z.2.2=fderiv ℝ (abstractCoverAtlasChart A p z.1 ∘ (abstractCoverAtlasChart A p w.1).symm)
      w.2.1.val w.2.2
    rw [he.fderiv_eq]
    exact hdown.2
  apply Subtype.ext
  rw [←hw,←hz]
  exact Quotient.sound hup

theorem abstractCoverUnitFibreProductSurjective :
    Surjective (abstractCoverUnitFibreProduct A p hLocal) := by
  intro z
  let x := z.val.1
  let y := z.val.2
  obtain ⟨j,hj⟩ := (B).cover x
  have hi : abstractUnitStateBase A y∈(A.chart j.i).source := by
    have hz : p x=abstractUnitStateBase A y := z.property
    rw [←hz]
    have hsource : j.sheet x∈(A.chart j.i).source := hj.2
    rw [congrFun j.over x]
    exact hsource
  have hy : y.val∈range (abstractTangentChartMap A j.i) := by
    rw [abstractTangentChartRange];exact hi
  obtain ⟨w,hw⟩ := hy
  let q : ((B).chart j).target := ⟨(B).chart j x,((B).chart j).map_source hj⟩
  have hq : q.val=w.1.val := by
    change abstractCoverAtlasChart A p j x=w.1.val
    rw [abstractCoverAtlasChartForward A p j,show p x=abstractUnitStateBase A y from z.property]
    change A.chart j.i (abstractTangentBase A y.val)=w.1.val
    rw [←hw]
    exact (A.chart j.i).right_inv w.1.property
  have hn : A.norm j.i w.1.val w.2=1 := by
    have h := y.property
    rw [←hw] at h
    exact h
  let v : AbstractManifoldUnitState B := ⟨abstractTangentChartMap B j (q,w.2),by
    change A.norm j.i q.val w.2=1
    rw [hq];exact hn⟩
  refine ⟨v,Subtype.ext (Prod.ext ?_ ?_)⟩
  · change ((B).chart j).symm ((B).chart j x)=x
    exact ((B).chart j).left_inv hj
  · apply Subtype.ext
    change abstractCoverTangentDown A p hLocal v.val=y.val
    change abstractTangentChartMap A j.i (⟨q.val,abstractCoverAtlasChartTarget A p j q.val q.property⟩,w.2)=y.val
    have he : (⟨q.val,abstractCoverAtlasChartTarget A p j q.val q.property⟩ :
        (A.chart j.i).target)=w.1 := Subtype.ext hq
    rw [he,hw]

def abstractCoverUnitFibreProductEquiv :
    AbstractManifoldUnitState B≃AbstractCoverPullbackState p (abstractUnitStateBase A) :=
  Equiv.ofBijective _ ⟨abstractCoverUnitFibreProductInjective A p hLocal,
    abstractCoverUnitFibreProductSurjective A p hLocal⟩

end
end HomogeneousRanders
