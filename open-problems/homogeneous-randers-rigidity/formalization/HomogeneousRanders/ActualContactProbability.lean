import HomogeneousRanders.ActualContactShellFullSupport
import HomogeneousRanders.ActualLiouvilleTraceCriterion

/-! Normalize the finite positive shell measure after its actual
radial projection onto the F-unit tangent bundle. The resulting
probability has full support and is invariant under the genuine
unit flow; it is the radial disintegration of the symplectic
density associated with the Hilbert form. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set MeasureTheory
open scoped ENNReal

def contactShellMeasure {n : ℕ} (F : SphereMetric (Fin (n+1))) :
    Measure (ActualContactShell F) :=
  Measure.comap Subtype.val (contactShellAmbientMeasure F)

def contactUnitRawMeasure {n : ℕ} (F : SphereMetric (Fin (n+1))) :
    Measure (UnitTangent F) :=
  Measure.map (actualContactShellNormalize F) (contactShellMeasure F)

def actualContactProbability {n : ℕ} (F : SphereMetric (Fin (n+1))) :
    Measure (UnitTangent F) :=
  ((contactUnitRawMeasure F) univ)⁻¹ • contactUnitRawMeasure F

theorem contactShellSubtypePush {n : ℕ} (F : SphereMetric (Fin (n+1))) :
    Measure.map Subtype.val (contactShellMeasure F)=contactShellAmbientMeasure F := by
  unfold contactShellMeasure
  rw [map_comap_subtype_coe (actualContactShellCompact F).isClosed.measurableSet]
  have h := Measure.restrict_add_restrict_compl (μ:=contactShellAmbientMeasure F)
    (actualContactShellCompact F).isClosed.measurableSet
  rwa [Measure.restrict_zero_set (contactShellAmbientMeasureSupported F),add_zero] at h

theorem contactUnitRawMeasureApply {n : ℕ} (F : SphereMetric (Fin (n+1)))
    (U : Set (UnitTangent F)) (hU : MeasurableSet U) :
    contactUnitRawMeasure F U=contactShellAmbientMeasure F (contactUnitNormalizedPreimage F U) := by
  unfold contactUnitRawMeasure contactShellMeasure contactUnitNormalizedPreimage
  rw [Measure.map_apply (actualContactShellNormalizeContinuous F).measurable hU,
    (MeasurableEmbedding.subtype_coe (actualContactShellCompact F).isClosed.measurableSet).comap_apply]

theorem contactUnitRawMass {n : ℕ} (hn : 1<n) (F : SphereMetric (Fin (n+1))) :
    0<contactUnitRawMeasure F univ ∧ contactUnitRawMeasure F univ<⊤ := by
  let x := localBasis (0:Fin (n+1))
  have hx : OnSphere x := actualCoordinateBasisSphere _
  obtain ⟨y⟩ := boundaryIndicatrixNonempty (by omega : 1≤n) F (actualRoundSphereAtlas n) x hx
  let u : UnitTangent F := ⟨(x,y.val),hx,y.property.1,y.property.2⟩
  rw [contactUnitRawMeasureApply F univ MeasurableSet.univ]
  exact ⟨contactShellPositiveNeighborhood F univ isOpen_univ ⟨u,mem_univ _⟩,
    (measure_mono (subset_univ _)).trans_lt (contactShellAmbientMeasureFinite F)⟩

theorem contactShellSubtypeFlowPreserved {n : ℕ} {F : SphereMetric (Fin (n+1))}
    {hAtlas : HasAtlas (ι:=Fin (n+1)) n} (P : ActualUnitFlowFamily F hAtlas) (t : ℝ) :
    Measure.map (actualContactShellFlow P t) (contactShellMeasure F)=contactShellMeasure F := by
  let m := contactShellMeasure F
  let f := actualContactShellFlow P t
  let S := contactShellTotalFlow P t
  have hE := MeasurableEmbedding.subtype_coe (actualContactShellCompact F).isClosed.measurableSet
  have inj : Function.Injective (fun μ : Measure (ActualContactShell F) => Measure.map Subtype.val μ) := by
    intro μ ν heq
    ext A hA
    have h := congrArg (fun m => m (Subtype.val '' A)) heq
    dsimp only at h
    rwa [hE.map_apply,hE.map_apply,Set.preimage_image_eq _ hE.injective] at h
  apply inj
  dsimp only
  rw [Measure.map_map hE.measurable (actualContactShellFlowContinuous P t).measurable]
  have he : (Subtype.val : ActualContactShell F→_) ∘ f=S ∘ Subtype.val := by
    funext x
    exact (contactShellTotalFlowOn P t x.val x.property).symm
  unfold f S at he
  rw [he,←Measure.map_map (contactShellTotalFlowMeasurable P t) hE.measurable,
    contactShellSubtypePush F,(contactShellMeasurePreserving P t).map_eq]

theorem contactUnitRawMeasurePreserved {n : ℕ} {F : SphereMetric (Fin (n+1))}
    (fl : UnitFlow n F) (t : ℝ) :
    MeasurePreserving (fl.flow t) (contactUnitRawMeasure F) (contactUnitRawMeasure F) := by
  let hAtlas := actualRoundSphereAtlas n
  let P := actualUnitFlowFamily F hAtlas
  have hf := (actualUnitFlowJointContinuous F hAtlas fl).comp
    (continuous_id.prodMk (continuous_const (y := t)))
  have hf' : Measurable (fl.flow t) := hf.measurable
  have hN := (actualContactShellNormalizeContinuous F).measurable
  refine ⟨hf',?_⟩
  unfold contactUnitRawMeasure
  rw [Measure.map_map hf' hN]
  have he : fl.flow t ∘ actualContactShellNormalize F=
    actualContactShellNormalize F ∘ actualContactShellFlow P t := by
    funext z
    apply Subtype.ext
    dsimp only [Function.comp_apply]
    rw [actualUnitFlowCanonicalEquality F hAtlas fl (actualContactShellNormalize F z) t]
    exact (actualContactShellNormalizeFlow P t z).symm
  rw [he,←Measure.map_map hN (actualContactShellFlowContinuous P t).measurable,
    contactShellSubtypeFlowPreserved P t]

theorem actualContactProbabilityProperties {n : ℕ} (hn : 1<n)
    (F : SphereMetric (Fin (n+1))) (fl : UnitFlow n F) :
    let μ := actualContactProbability F
    μ univ=1 ∧
      (∀ U : Set (UnitTangent F),IsOpen U→U.Nonempty→μ U≠0) ∧
      (∀ t,MeasurePreserving (fl.flow t) μ μ) ∧ Integrable (stateRicci F) μ := by
  let μ := actualContactProbability F
  let m := contactUnitRawMeasure F
  have hm := contactUnitRawMass hn F
  have hμ : μ univ=1 := by
    change (m univ)⁻¹*m univ=1
    exact ENNReal.inv_mul_cancel hm.1.ne' hm.2.ne
  have hfull : ∀ U : Set (UnitTangent F),IsOpen U→U.Nonempty→μ U≠0 := by
    intro U hU hUN
    have hg : 0<m U := by rw [contactUnitRawMeasureApply F U hU.measurableSet];exact contactShellPositiveNeighborhood F U hU hUN
    change (m univ)⁻¹*m U≠0
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr hm.2.ne) hg.ne'
  have hp : ∀ t,MeasurePreserving (fl.flow t) μ μ := by
    intro t
    have h := contactUnitRawMeasurePreserved fl t
    refine ⟨h.measurable,?_⟩
    apply Measure.ext
    intro U hU
    rw [Measure.map_apply h.measurable hU]
    change (m univ)⁻¹*m (fl.flow t ⁻¹' U)=(m univ)⁻¹*m U
    rw [←Measure.map_apply h.measurable hU,h.map_eq]
  letI : IsFiniteMeasure μ := ⟨by rw [hμ];exact ENNReal.one_lt_top⟩
  letI : CompactSpace (UnitTangent F) :=
    isCompact_iff_compactSpace.mp (actualFinslerUnitTangentCompact F)
  have hRic := actualStateRicciContinuous F (actualRoundSphereAtlas n)
  obtain ⟨M,hM⟩ := isCompact_univ.bddAbove_image hRic.norm.continuousOn
  have hI : Integrable (stateRicci F) μ :=
    (integrable_const M).mono' hRic.aestronglyMeasurable
      (ae_of_all _ (fun z=>hM ⟨z,mem_univ z,rfl⟩))
  exact ⟨hμ,hfull,hp,hI⟩

theorem actualCanonicalContactTraceCriterion {n : ℕ} (hn : 1<n)
    (F : SphereMetric (Fin (n+1))) (fl : UnitFlow n F)
    (Ψ : SphereDiffeomorphism (Fin (n+1)))
    (hEnd : ∀ z,(fl.flow Real.pi z).val.1=Ψ.f z.val.1)
    (hNC : ∀ z t,0<t→t<Real.pi→¬ConjugateAt n F (fun r=>(fl.flow r z).val.1) t) :
    let μ := actualContactProbability F
    (∫ z,stateRicci F z ∂μ)≤((n-1:ℕ):ℝ) ∧
      ((∫ z,stateRicci F z ∂μ)=((n-1:ℕ):ℝ)↔ConstantFlag n F 1) := by
  obtain ⟨hμ,hfull,hp,hI⟩ := actualContactProbabilityProperties hn F fl
  exact actualLiouvilleTraceCriterion n hn F fl Ψ (actualContactProbability F)
    hμ hfull hp hI hEnd hNC

end
end HomogeneousRanders
