import HomogeneousRanders.ActualContactCompactShell
import HomogeneousRanders.ActualRoundSphereAtlas

/-! Two actual stereographic charts, with disjoint hemisphere
assignment. The local shell densities use literal chart energy;
their domains are bounded away from the zero section. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set MeasureTheory
open scoped ContDiff ENNReal

def contactShellChart (n : ℕ) : Bool→SphereChart (Fin (n+1)) n
  | false=>actualStereoSphereChart n 1 (by norm_num)
  | true=>actualStereoSphereChart n (-1) (by norm_num)

def contactHemisphereTag {n : ℕ} (x : Vec (Fin (n+1))) : Bool :=
  decide (0<x 0)

theorem contactHemisphereChartCovers {n : ℕ} (x : Vec (Fin (n+1))) (hx : OnSphere x) :
    x∈(contactShellChart n (contactHemisphereTag x)).X ''
      (contactShellChart n (contactHemisphereTag x)).U := by
  by_cases h : 0<x 0
  · have htag : contactHemisphereTag x=true := by simp [contactHemisphereTag,h]
    rw [htag]
    change x∈actualStereoX (-1) '' univ
    rw [actualStereoXImage (-1) (by norm_num)]
    refine ⟨?_,hx⟩
    change (-1:ℝ)*x 0≠1
    linarith
  · have htag : contactHemisphereTag x=false := by simp [contactHemisphereTag,h]
    rw [htag]
    change x∈actualStereoX 1 '' univ
    rw [actualStereoXImage 1 (by norm_num)]
    refine ⟨?_,hx⟩
    change (1:ℝ)*x 0≠1
    linarith

theorem contactHemisphereTagMeasurable {n : ℕ} :
    Measurable (contactHemisphereTag : Vec (Fin (n+1))→Bool) := by
  have h : MeasurableSet {x : Vec (Fin (n+1))|0<x 0} :=
    isOpen_lt continuous_const (continuous_apply 0) |>.measurableSet
  have he : (contactHemisphereTag : Vec (Fin (n+1))→Bool)=
      Set.piecewise {x : Vec (Fin (n+1))|0<x 0} (fun _=>true) (fun _=>false) := by
    funext x
    by_cases hx : 0<x 0 <;> simp [contactHemisphereTag,Set.piecewise,hx]
  rw [he]
  exact measurable_const.piecewise h measurable_const

def contactShellChartDomain {n : ℕ} (F : SphereMetric (Fin (n+1))) (i : Bool) :
    Set (ChartPhase n) :=
  {z | actualContactChartWrite (contactShellChart n i) z∈actualContactShellLocus F ∧
    contactHemisphereTag ((actualContactChartWrite (contactShellChart n i) z).1)=i}

theorem contactShellChartWriteContinuous {n : ℕ} (i : Bool) :
    Continuous (actualContactChartWrite (contactShellChart n i)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (actualContactChartWriteSmooth (contactShellChart n i) p.1 p.2
    (by cases i <;> exact mem_univ _)).continuousAt

theorem contactShellChartDomainMeasurable {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (i : Bool) :
    MeasurableSet (contactShellChartDomain F i) := by
  have h1 := (actualContactShellCompact F).isClosed.measurableSet.preimage
    (contactShellChartWriteContinuous i).measurable
  have h2 := (measurableSet_singleton i).preimage
    (contactHemisphereTagMeasurable.comp (measurable_fst.comp
      (contactShellChartWriteContinuous (n:=n) i).measurable))
  exact h1.inter h2

def contactShellAmbientMeasure {n : ℕ} (F : SphereMetric (Fin (n+1))) :
    Measure (Vec (Fin (n+1))×Vec (Fin (n+1))) :=
  ∑ i : Bool,Measure.map (actualContactChartWrite (contactShellChart n i))
    (((volume : Measure (ChartPhase n)).withDensity
      (actualChartSymplecticDensity F (contactShellChart n i))).restrict
      (contactShellChartDomain F i))

theorem contactShellAmbientMeasureApply {n : ℕ}
    (F : SphereMetric (Fin (n+1)))
    (A : Set (Vec (Fin (n+1))×Vec (Fin (n+1)))) (hA : MeasurableSet A) :
    contactShellAmbientMeasure F A=
      ∑ i : Bool, ∫⁻ z in (contactShellChartDomain F i) ∩
        (actualContactChartWrite (contactShellChart n i) ⁻¹' A),
        actualChartSymplecticDensity F (contactShellChart n i) z := by
  classical
  unfold contactShellAmbientMeasure
  rw [Measure.finset_sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  let W := actualContactChartWrite (contactShellChart n i)
  have hW := (contactShellChartWriteContinuous (n:=n) i).measurable
  have hd := contactShellChartDomainMeasurable F i
  rw [Measure.map_apply hW hA,Measure.restrict_apply (hW hA),withDensity_apply _ ((hW hA).inter hd)]
  rw [inter_comm]

theorem contactShellAmbientMeasureSupported {n : ℕ}
    (F : SphereMetric (Fin (n+1))) :
    contactShellAmbientMeasure F (actualContactShellLocus F)ᶜ=0 := by
  rw [contactShellAmbientMeasureApply F _ (actualContactShellCompact F).isClosed.measurableSet.compl]
  apply Finset.sum_eq_zero
  intro i hi
  have he : contactShellChartDomain F i ∩
      (actualContactChartWrite (contactShellChart n i) ⁻¹' (actualContactShellLocus F)ᶜ)=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact hz.2 hz.1.1
  rw [he,setLIntegral_empty]

end
end HomogeneousRanders
