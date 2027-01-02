import HomogeneousRanders.AbstractCanonicalCrossChart

/-! The quotient tangent-state construction carries the actual
local tangent charts. Openness is checked on every chart of the
sigma-domain using its true derivative transition. It is not an
assumed smooth bundle structure. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Topology Filter
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)

abbrev AbstractTangentChartDomain (i : I) := (A.chart i).target × Vec (Fin n)

def abstractTangentChartMap (i : I) (z : AbstractTangentChartDomain A i) :
    AbstractManifoldTangent A := Quotient.mk _ ⟨i,z⟩

theorem abstractTangentChartMapContinuous (i : I) :
    Continuous (abstractTangentChartMap A i) :=
  (continuous_quotient_mk' (s:=abstractTangentSetoid A)).comp (continuous_sigmaMk (i:=i))

def abstractTangentOverlap (j i : I) : Set (AbstractTangentChartDomain A j) :=
  {z | (A.chart j).symm z.1.val∈(A.chart i).source}

theorem abstractTangentOverlapOpen (j i : I) : IsOpen (abstractTangentOverlap A j i) := by
  exact (A.chart i).open_source.preimage
    ((A.chart j).continuousOn_invFun.comp_continuous
      (continuous_subtype_val.comp continuous_fst) (fun z=>z.1.property))

def abstractTangentOverlapMap (j i : I) (z : abstractTangentOverlap A j i) :
    AbstractTangentChartDomain A i :=
  (⟨abstractChartTransition A j i z.val.1.val,
    abstractChartTransitionTarget A j i z.val.1.val z.property⟩,
    fderiv ℝ (abstractChartTransition A j i) z.val.1.val z.val.2)

theorem abstractTangentOverlapMapContinuous (j i : I) :
    Continuous (abstractTangentOverlapMap A j i) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let q := fun w : abstractTangentOverlap A j i=>w.val.1.val
  let v := fun w : abstractTangentOverlap A j i=>w.val.2
  have hq : Continuous q := continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hv : Continuous v := continuous_snd.comp continuous_subtype_val
  have hT := A.transitionSmooth j i (q z) z.val.1.property z.property
  have hQc := hT.continuousAt.comp hq.continuousAt
  have hVc := ((hT.fderiv_right (m:=0) (by simp)).continuousAt).comp hq.continuousAt
  exact ContinuousAt.prodMk (IsInducing.subtypeVal.continuousAt_iff.mpr hQc) (hVc.clm_apply hv.continuousAt)

theorem abstractTangentChartMapInjective (i : I) :
    Injective (abstractTangentChartMap A i) := by
  intro z w h
  have he := Quotient.exact h
  have hb : (A.chart i).symm z.1.val=(A.chart i).symm w.1.val := he.1
  have hq : z.1=w.1 := Subtype.ext ((A.chart i).symm.injOn z.1.property w.1.property hb)
  have hv : w.2=z.2 := by
    have h' := he.2
    change w.2=fderiv ℝ (abstractChartTransition A i i) z.1.val z.2 at h'
    rw [abstractChartTransitionSelfDerivative A i z.1.val z.1.property] at h'
    exact h'
  exact Prod.ext hq hv.symm

theorem abstractTangentChartTransitionEq (j i : I) (z : abstractTangentOverlap A j i) :
    abstractTangentChartMap A j z.val=
      abstractTangentChartMap A i (abstractTangentOverlapMap A j i z) := by
  apply Quotient.sound
  refine ⟨?_,rfl⟩
  exact (abstractChartTransitionBase A j i z.val.1.val z.property).symm

theorem abstractTangentChartMapOpen (i : I) :
    IsOpenMap (abstractTangentChartMap A i) := by
  intro U hU
  change IsOpen ((Quotient.mk (abstractTangentSetoid A)) ⁻¹' (abstractTangentChartMap A i '' U))
  apply isOpen_sigma_iff.mpr
  intro j
  let W := abstractTangentOverlap A j i
  let V : Set W := abstractTangentOverlapMap A j i ⁻¹' U
  have hV : IsOpen V := hU.preimage (abstractTangentOverlapMapContinuous A j i)
  have he : (fun z : AbstractTangentChartDomain A j=> (⟨j,z⟩ : AbstractLocalTangentState A)) ⁻¹'
      ((Quotient.mk (abstractTangentSetoid A)) ⁻¹' (abstractTangentChartMap A i '' U))=
      (Subtype.val : W→AbstractTangentChartDomain A j) '' V := by
    ext z
    constructor
    · rintro ⟨w,hw,he⟩
      have hrel := Quotient.exact he.symm
      have hj : z∈W := by
        change (A.chart j).symm z.1.val∈(A.chart i).source
        have hh : (A.chart j).symm z.1.val = (A.chart i).symm w.1.val := hrel.1
        rw [hh]
        exact (A.chart i).map_target w.1.property
      let zs : W := ⟨z,hj⟩
      have hz : abstractTangentOverlapMap A j i zs=w := by
        apply Prod.ext
        · apply Subtype.ext
          exact abstractLocalTangentSameCoordinate A ⟨j,z⟩ ⟨i,w⟩ hrel.1
        · exact hrel.2.symm
      exact ⟨zs,by change abstractTangentOverlapMap A j i zs∈U;rw [hz];exact hw,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨abstractTangentOverlapMap A j i z,hz,
        (abstractTangentChartTransitionEq A j i z).symm⟩
  rw [he]
  exact (abstractTangentOverlapOpen A j i).isOpenMap_subtype_val _ hV

theorem abstractTangentChartOpenEmbedding (i : I) :
    IsOpenEmbedding (abstractTangentChartMap A i) :=
  isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨abstractTangentChartMapContinuous A i,abstractTangentChartMapInjective A i,
      abstractTangentChartMapOpen A i⟩

end
end HomogeneousRanders
