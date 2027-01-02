import HomogeneousRanders.AbstractActualAtlasMetricScale

/-! Actual tangent and unit-state identification under a constant
positive rescaling. The maps are induced by genuine local tangent
representatives, and the inverse is obtained by reciprocal scalar
multiplication. In charts, the base and velocity are read exactly. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I) (s : ℝ) (hs : 0<s)
local notation "B" => abstractActualScaledAtlas A s hs

def abstractActualScaledLocalState (c : ℝ) (z : AbstractLocalTangentState A) :
    AbstractLocalTangentState B :=
  ⟨z.1,(z.2.1,c • z.2.2)⟩

set_option linter.unusedSectionVars false in
theorem abstractActualScaledLocalStateRel (c : ℝ) (z w : AbstractLocalTangentState A)
    (h : abstractLocalTangentRel A z w) :
    abstractLocalTangentRel B (abstractActualScaledLocalState A s hs c z)
      (abstractActualScaledLocalState A s hs c w) := by
  refine ⟨h.1,?_⟩
  change c • w.2.2=fderiv ℝ (abstractChartTransition A z.1 w.1) z.2.1.val (c • z.2.2)
  rw [map_smul,h.2]

def abstractActualScaledTangent (c : ℝ) : AbstractManifoldTangent A→AbstractManifoldTangent B :=
  Quotient.map (abstractActualScaledLocalState A s hs c) (abstractActualScaledLocalStateRel A s hs c)

def abstractActualUnscaledLocalState (c : ℝ) (z : AbstractLocalTangentState B) :
    AbstractLocalTangentState A :=
  ⟨z.1,(z.2.1,c • z.2.2)⟩

set_option linter.unusedSectionVars false in
theorem abstractActualUnscaledLocalStateRel (c : ℝ) (z w : AbstractLocalTangentState B)
    (h : abstractLocalTangentRel B z w) :
    abstractLocalTangentRel A (abstractActualUnscaledLocalState A s hs c z)
      (abstractActualUnscaledLocalState A s hs c w) := by
  refine ⟨h.1,?_⟩
  change c • w.2.2=fderiv ℝ (abstractChartTransition A z.1 w.1) z.2.1.val (c • z.2.2)
  rw [map_smul,h.2]
  rfl

def abstractActualUnscaledTangent (c : ℝ) : AbstractManifoldTangent B→AbstractManifoldTangent A :=
  Quotient.map (abstractActualUnscaledLocalState A s hs c) (abstractActualUnscaledLocalStateRel A s hs c)

theorem abstractActualScaledTangentNorm (c : ℝ) (hc : 0<c) (z : AbstractManifoldTangent A) :
    abstractTangentNorm B (abstractActualScaledTangent A s hs c z)=s*c*abstractTangentNorm A z := by
  obtain ⟨w,rfl⟩ := Quotient.exists_rep z
  change s*A.norm w.1 w.2.1.val (c • w.2.2)=s*c*A.norm w.1 w.2.1.val w.2.2
  rw [A.normHomogeneous w.1 w.2.1.val w.2.2 c w.2.1.property hc]
  ring

theorem abstractActualUnscaledTangentNorm (c : ℝ) (hc : 0<c) (z : AbstractManifoldTangent B) :
    abstractTangentNorm A (abstractActualUnscaledTangent A s hs c z)=c/s*abstractTangentNorm B z := by
  obtain ⟨w,rfl⟩ := Quotient.exists_rep z
  change A.norm w.1 w.2.1.val (c • w.2.2)=c/s*(s*A.norm w.1 w.2.1.val w.2.2)
  rw [A.normHomogeneous w.1 w.2.1.val w.2.2 c w.2.1.property hc]
  field_simp [hs.ne']

def abstractActualScaledUnit : AbstractManifoldUnitState A→AbstractManifoldUnitState B :=
  fun z=>⟨abstractActualScaledTangent A s hs s⁻¹ z.val,by
    rw [abstractActualScaledTangentNorm A s hs s⁻¹ (inv_pos.mpr hs),z.property,mul_one,mul_inv_cancel₀ hs.ne']⟩

def abstractActualUnscaledUnit : AbstractManifoldUnitState B→AbstractManifoldUnitState A :=
  fun z=>⟨abstractActualUnscaledTangent A s hs s z.val,by
    rw [abstractActualUnscaledTangentNorm A s hs s hs,z.property,mul_one,div_self hs.ne']⟩

theorem abstractActualScaledUnitLeftInverse (z : AbstractManifoldUnitState A) :
    abstractActualUnscaledUnit A s hs (abstractActualScaledUnit A s hs z)=z := by
  apply Subtype.ext
  obtain ⟨w,hw⟩ := Quotient.exists_rep z.val
  change abstractActualUnscaledTangent A s hs s (abstractActualScaledTangent A s hs s⁻¹ z.val)=z.val
  rw [←hw]
  change Quotient.mk (abstractTangentSetoid A) ⟨w.1,(w.2.1,s • (s⁻¹ • w.2.2))⟩=_
  rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]

theorem abstractActualScaledUnitRightInverse (z : AbstractManifoldUnitState B) :
    abstractActualScaledUnit A s hs (abstractActualUnscaledUnit A s hs z)=z := by
  apply Subtype.ext
  obtain ⟨w,hw⟩ := Quotient.exists_rep z.val
  change abstractActualScaledTangent A s hs s⁻¹ (abstractActualUnscaledTangent A s hs s z.val)=z.val
  rw [←hw]
  change Quotient.mk (abstractTangentSetoid B) ⟨w.1,(w.2.1,s⁻¹ • (s • w.2.2))⟩=_
  rw [smul_smul,inv_mul_cancel₀ hs.ne',one_smul]

theorem abstractActualScaledTangentBase (c : ℝ) (z : AbstractManifoldTangent A) :
    abstractTangentBase B (abstractActualScaledTangent A s hs c z)=abstractTangentBase A z := by
  obtain ⟨w,rfl⟩ := Quotient.exists_rep z
  rfl

theorem abstractActualScaledTangentVelocity (c : ℝ) (z : AbstractManifoldTangent A)
    (i : I) (hi : abstractTangentBase A z∈(A.chart i).source) :
    abstractTangentCoordinateVelocity B i (abstractActualScaledTangent A s hs c z)=
      c • abstractTangentCoordinateVelocity A i z := by
  obtain ⟨w,rfl⟩ := Quotient.exists_rep z
  change abstractTangentCoordinateVelocity B i
    (abstractTangentChartMap B w.1 (w.2.1,c • w.2.2))=
    c • abstractTangentCoordinateVelocity A i (abstractTangentChartMap A w.1 w.2)
  have hB : ((abstractActualScaledAtlas A s hs).chart w.1).symm w.2.1.val ∈ ((abstractActualScaledAtlas A s hs).chart i).source := hi
  have hA : (A.chart w.1).symm w.2.1.val ∈ (A.chart i).source := hi
  rw [abstractTangentCoordinateVelocityMk B i w.1 (w.2.1,c • w.2.2) hB,
    abstractTangentCoordinateVelocityMk A i w.1 w.2 hA,map_smul]
  rfl

theorem abstractActualScaledUnitCoordinate (z : AbstractManifoldUnitState A)
    (i : I) (hi : abstractUnitStateBase A z∈(A.chart i).source) :
    abstractUnitStateBase B (abstractActualScaledUnit A s hs z)=abstractUnitStateBase A z ∧
    abstractStatePosition B i (abstractActualScaledUnit A s hs z)=abstractStatePosition A i z ∧
    abstractStateVelocity B i (abstractActualScaledUnit A s hs z)=s⁻¹ • abstractStateVelocity A i z := by
  have hb := abstractActualScaledTangentBase A s hs s⁻¹ z.val
  refine ⟨hb,?_,abstractActualScaledTangentVelocity A s hs s⁻¹ z.val i hi⟩
  change (abstractActualScaledAtlas A s hs).chart i (abstractTangentBase B (abstractActualScaledTangent A s hs s⁻¹ z.val)) =
    A.chart i (abstractTangentBase A z.val)
  rw [hb]
  rfl

theorem abstractActualScaledTangentContinuous (c : ℝ) :
    Continuous (abstractActualScaledTangent A s hs c) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  apply continuous_sigma_iff.mpr
  intro i
  change Continuous (fun z : AbstractTangentChartDomain A i =>
    abstractTangentChartMap B i (z.1,c • z.2))
  exact (abstractTangentChartMapContinuous B i).comp
    (continuous_fst.prodMk (continuous_const.smul continuous_snd))

theorem abstractActualUnscaledTangentContinuous (c : ℝ) :
    Continuous (abstractActualUnscaledTangent A s hs c) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  apply continuous_sigma_iff.mpr
  intro i
  change Continuous (fun z : AbstractTangentChartDomain B i =>
    abstractTangentChartMap A i (z.1,c • z.2))
  exact (abstractTangentChartMapContinuous A i).comp
    (continuous_fst.prodMk (continuous_const.smul continuous_snd))

theorem abstractActualScaledUnitContinuous :
    Continuous (abstractActualScaledUnit A s hs) :=
  ((abstractActualScaledTangentContinuous A s hs s⁻¹).comp continuous_subtype_val).subtype_mk _

theorem abstractActualUnscaledUnitContinuous :
    Continuous (abstractActualUnscaledUnit A s hs) :=
  ((abstractActualUnscaledTangentContinuous A s hs s).comp continuous_subtype_val).subtype_mk _

def abstractActualScaledUnitHomeomorph : AbstractManifoldUnitState A ≃ₜ AbstractManifoldUnitState B :=
  ⟨⟨abstractActualScaledUnit A s hs,abstractActualUnscaledUnit A s hs,
    abstractActualScaledUnitLeftInverse A s hs,abstractActualScaledUnitRightInverse A s hs⟩,
    abstractActualScaledUnitContinuous A s hs,abstractActualUnscaledUnitContinuous A s hs⟩

end
end HomogeneousRanders
