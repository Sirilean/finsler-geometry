import HomogeneousRanders.AbstractSmoothFinslerAtlas

/-! The actual tangent-state quotient has a genuine base projection
and norm. Its unit fibre at any manifold point is the continuous
image of the compact local indicatrix, not an assumed compact set
for the completeness argument. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Topology Filter
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)

theorem abstractLocalStateBaseContinuous :
    Continuous (abstractLocalStateBase A) := by
  apply continuous_sigma_iff.mpr
  intro i
  exact (A.chart i).continuousOn_invFun.comp_continuous
    (continuous_subtype_val.comp continuous_fst) (fun z=>z.1.property)

theorem abstractLocalStateNormContinuous :
    Continuous (abstractLocalStateNorm A) := by
  apply continuous_sigma_iff.mpr
  intro i
  exact (A.normContinuous i).comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    (fun z=>z.1.property)

theorem abstractTangentBaseContinuous :
    Continuous (abstractTangentBase A) :=
  (abstractLocalStateBaseContinuous A).quotient_lift _

theorem abstractTangentNormContinuous :
    Continuous (abstractTangentNorm A) :=
  (abstractLocalStateNormContinuous A).quotient_lift _

def abstractUnitStateBase : AbstractManifoldUnitState A→M :=
  abstractTangentBase A ∘ Subtype.val

theorem abstractUnitStateBaseContinuous : Continuous (abstractUnitStateBase A) :=
  (abstractTangentBaseContinuous A).comp continuous_subtype_val

def abstractAtlasGauge (i : I) (q : (A.chart i).target) : CollapseGauge n where
  N := A.norm i q.val
  continuousN := (A.normContinuous i).comp_continuous
    (continuous_const.prodMk continuous_id) (fun _=>q.property)
  zeroN := A.normZero i q.val q.property
  positiveN := fun w hw=>A.normPositive i q.val w q.property hw
  homogeneousN := fun w r hr=>A.normHomogeneous i q.val w r q.property hr

def abstractChartUnitState (i : I) (q : (A.chart i).target)
    (u : AbstractGaugeUnit (abstractAtlasGauge A i q)) : AbstractManifoldUnitState A :=
  ⟨Quotient.mk _ ⟨i,(q,u.val)⟩,u.property⟩

theorem abstractChartUnitStateContinuous (i : I) (q : (A.chart i).target) :
    Continuous (abstractChartUnitState A i q) := by
  have h : Continuous (fun u : AbstractGaugeUnit (abstractAtlasGauge A i q)=>
      (⟨i,(q,u.val)⟩ : AbstractLocalTangentState A)) :=
    continuous_sigmaMk.comp (continuous_const.prodMk continuous_subtype_val)
  exact (((continuous_quotient_mk' (s:=abstractTangentSetoid A)).comp h).subtype_mk _)

theorem abstractChartUnitStateExactFibre (i : I) (q : (A.chart i).target) :
    range (abstractChartUnitState A i q)=
      {z : AbstractManifoldUnitState A | abstractUnitStateBase A z=(A.chart i).symm q.val} := by
  ext z
  constructor
  · rintro ⟨u,rfl⟩
    rfl
  · intro hz
    obtain ⟨w,hw⟩ := Quotient.exists_rep z.val
    have hb : abstractLocalStateBase A w=(A.chart i).symm q.val := by
      change abstractTangentBase A z.val= _ at hz
      rw [←hw] at hz
      exact hz
    have hn : abstractLocalStateNorm A w=1 := by
      have h := z.property
      rw [←hw] at h
      exact h
    have hi : abstractLocalStateBase A w∈(A.chart i).source := by
      rw [hb]
      exact (A.chart i).map_target q.property
    let v := fderiv ℝ (abstractChartTransition A w.1 i) w.2.1.val w.2.2
    have hq : abstractChartTransition A w.1 i w.2.1.val=q.val := by
      change A.chart i (abstractLocalStateBase A w)=q.val
      rw [hb,(A.chart i).right_inv q.property]
    have hv : A.norm i q.val v=1 := by
      have h := A.normTransition w.1 i w.2.1.val w.2.2 w.2.1.property hi
      change A.norm i (abstractChartTransition A w.1 i w.2.1.val) v=abstractLocalStateNorm A w at h
      rw [hq,hn] at h
      exact h
    let u : AbstractGaugeUnit (abstractAtlasGauge A i q) := ⟨v,hv⟩
    refine ⟨u,Subtype.ext ?_⟩
    change Quotient.mk (abstractTangentSetoid A) ⟨i,(q,v)⟩=z.val
    rw [←hw]
    exact (Quotient.sound (show abstractLocalTangentRel A w ⟨i,(q,v)⟩ from ⟨hb,rfl⟩)).symm

theorem abstractUnitStateFibreCompact (hn : 1≤n) (x : M) :
    IsCompact {z : AbstractManifoldUnitState A | abstractUnitStateBase A z=x} := by
  obtain ⟨i,hi⟩ := A.cover x
  let q : (A.chart i).target := ⟨A.chart i x,(A.chart i).map_source hi⟩
  letI := abstractGaugeUnitCompact hn (abstractAtlasGauge A i q)
  have h := isCompact_range (abstractChartUnitStateContinuous A i q)
  rw [abstractChartUnitStateExactFibre A i q] at h
  change IsCompact {z : AbstractManifoldUnitState A | abstractUnitStateBase A z=(A.chart i).symm (A.chart i x)} at h
  rwa [(A.chart i).left_inv hi] at h

end
end HomogeneousRanders
