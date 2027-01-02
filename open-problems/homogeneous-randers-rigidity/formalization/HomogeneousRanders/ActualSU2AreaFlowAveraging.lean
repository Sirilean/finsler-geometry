import HomogeneousRanders.ActualSU2RotatedMeanProduct

/-! Exact Bochner averaging for the actual body flow. The only
measure premise is the remaining geometric area-preservation
theorem. Joint measurability and Fubini use a finite time
measure; absolute integrability is checked through the same
measure-preserving maps, not presumed. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped Interval
open Filter Topology Set MeasureTheory

def su2FlowTimeMeasure : Measure ℝ := volume.restrict (Ioo 0 Real.pi)

instance : IsFiniteMeasure su2FlowTimeMeasure := by unfold su2FlowTimeMeasure; infer_instance

theorem su2FlowTimeIntegral (f : ℝ → ℝ) :
    (∫ t, f t ∂su2FlowTimeMeasure)=(∫ t in (0:ℝ)..Real.pi, f t) := by
  unfold su2FlowTimeMeasure
  rw [intervalIntegral.integral_of_le Real.pi_pos.le,integral_Ioc_eq_integral_Ioo]

theorem actualPreservingIntegralComp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (f : α → β) (hf : MeasurePreserving f μ ν)
    (g : β → ℝ) (hg : Measurable g) :
    (∫ x, g (f x) ∂μ)=(∫ y, g y ∂ν) := by
  rw [←hf.map_eq]
  exact (integral_map hf.measurable.aemeasurable
    (hg.aestronglyMeasurable)).symm

theorem actualPreservingIntegrableComp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (f : α → β) (hf : MeasurePreserving f μ ν)
    (g : β → ℝ) (hg : Measurable g) :
    Integrable (fun x => g (f x)) μ ↔ Integrable g ν := by
  rw [←hf.map_eq]
  exact (integrable_map_measure hg.aestronglyMeasurable hf.measurable.aemeasurable).symm

theorem actualSU2FlowAverageIntegral (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (μ : Measure SU2BodySphere) [IsFiniteMeasure μ]
    (hpres : ∀ t, MeasurePreserving (actualSU2BodyFlow F hF hAtlas t) μ μ)
    (g : SU2BodySphere → ℝ) (hg : Measurable g) (hI : Integrable g μ) :
    (∫ n, (∫ t in (0:ℝ)..Real.pi, g (actualSU2BodyFlow F hF hAtlas t n)) ∂μ)=
      Real.pi*(∫ n, g n ∂μ) := by
  let G := fun p : ℝ×SU2BodySphere => g (actualSU2BodyFlow F hF hAtlas p.1 p.2)
  have hG : Measurable G := hg.comp (su2ActualBodyFlowJointMeasurable F hF hAtlas)
  have hGint : Integrable G (su2FlowTimeMeasure.prod μ) := by
    apply (integrable_prod_iff hG.aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall (fun t =>
        (actualPreservingIntegrableComp μ μ _ (hpres t) g hg).mpr hI)
    · have he : (fun t => ∫ n, ‖G (t,n)‖ ∂μ)=
          (fun _ : ℝ => ∫ n, ‖g n‖ ∂μ) := by
        funext t
        exact actualPreservingIntegralComp μ μ _ (hpres t) (fun n => ‖g n‖) hg.norm
      rw [he]
      exact integrable_const _
  have hEq : ∀ t, (∫ n, G (t,n) ∂μ)=∫ n, g n ∂μ :=
    fun t => actualPreservingIntegralComp μ μ _ (hpres t) g hg
  calc
    _ = ∫ n, ∫ t, G (t,n) ∂su2FlowTimeMeasure ∂μ := by
      congr 1
      funext n
      exact (su2FlowTimeIntegral (fun t => G (t,n))).symm
    _ = ∫ t, ∫ n, G (t,n) ∂μ ∂su2FlowTimeMeasure :=
      (integral_integral_swap hGint).symm
    _ = _ := by
      simp_rw [hEq]
      rw [su2FlowTimeIntegral,intervalIntegral.integral_const]
      simp

theorem actualSU2FlowWeightedAverageIntegral (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (μ : Measure SU2BodySphere) [IsFiniteMeasure μ]
    (hpres : ∀ t, MeasurePreserving (actualSU2BodyFlow F hF hAtlas t) μ μ)
    (w g : SU2BodySphere → ℝ) (hw : Measurable w) (hg : Measurable g)
    (hI : Integrable (fun n => w n*g n) μ)
    (hInv : ∀ t n, w (actualSU2BodyFlow F hF hAtlas t n)=w n) :
    (∫ n, w n*(∫ t in (0:ℝ)..Real.pi, g (actualSU2BodyFlow F hF hAtlas t n)) ∂μ)=
      Real.pi*(∫ n, w n*g n ∂μ) := by
  have h := actualSU2FlowAverageIntegral F hF hAtlas μ hpres
    (fun n => w n*g n) (hw.mul hg) hI
  simp_rw [hInv,intervalIntegral.integral_const_mul] at h
  exact h

end
end HomogeneousRanders
