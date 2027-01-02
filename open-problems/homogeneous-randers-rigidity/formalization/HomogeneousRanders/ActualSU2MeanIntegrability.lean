import HomogeneousRanders.ActualSU2MeanIntegrals

/-! Prove the missing integrability hypotheses in the polar
FTC helpers using the actual compact gradient bound and
the exact integrable arcsine envelope. Thus both endpoint
integrals hold for the actual support, not a supplied
integrable surrogate. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff Interval
open Filter Topology Set MeasureTheory

theorem su2BodyDirectionUnitClosed (θ z : ℝ) (hz : -1≤z) (hz' : z≤1) :
    dot (bodyDirection θ z) (bodyDirection θ z)=1 := by
  rcases eq_or_lt_of_le hz with h|h
  · rw [←h,su2BodyDirectionAtSouth];exact su2SouthUnit
  rcases eq_or_lt_of_le hz' with h'|h'
  · rw [h',su2BodyDirectionAtNorth];exact su2NorthUnit
  exact su2BodyDirectionUnit θ z h h'

theorem actualSU2CylinderSupportContinuousHeight (F : SphereMetric (QIndex 1)) (θ : ℝ) :
    ContinuousOn (fun z => su2CylinderSupport F (θ,z)) (Icc (-1:ℝ) 1) := by
  have hdir : Continuous (fun z => bodyDirection θ z) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [bodyDirection] <;> fun_prop
  intro z hz
  exact ((actualSU2BodySupportSmooth F _ (su2BodyDirectionUnitClosed θ z hz.1 hz.2)).continuousAt.comp
    hdir.continuousAt).continuousWithinAt

theorem actualSU2CylinderHeightContinuousInterior (F : SphereMetric (QIndex 1)) (θ : ℝ) :
    ContinuousOn (su2CylinderDHeight F θ) (Ioo (-1:ℝ) 1) := by
  intro z hz
  have hs := su2CylinderSupportSmooth F θ z hz.1 hz.2
  have hm : ContDiffAt ℝ ∞ (fun r : ℝ => (θ,r)) z := by fun_prop
  have hc := ((hs.fderiv_right (by simp)).comp z hm).clm_apply
    (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ => ((0:ℝ),(1:ℝ))) z)
  exact hc.continuousAt.continuousWithinAt

theorem actualSU2HeightDerivativeIntegrable (F : SphereMetric (QIndex 1)) (θ : ℝ) :
    IntervalIntegrable (su2CylinderDHeight F θ) volume (-1) 1 := by
  obtain ⟨M,hM,hbound⟩ := actualSU2HeightDerivativeBound F
  have hI : IntervalIntegrable (fun z => M*(Real.sqrt (1-z^2))⁻¹) volume (-1) 1 :=
    arcsineEnvelopeIntegrable.const_mul M
  have hlen : (-1:ℝ)≤1 := by norm_num
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hlen] at hI ⊢
  have hm := (actualSU2CylinderHeightContinuousInterior F θ).aestronglyMeasurable (μ := volume) measurableSet_Ioo
  have hle : (fun z => ‖su2CylinderDHeight F θ z‖) ≤ᵐ[volume.restrict (Ioo (-1:ℝ) 1)]
      (fun z => M*(Real.sqrt (1-z^2))⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    rw [Real.norm_eq_abs]
    exact hbound θ z hz.1 hz.2
  exact hI.mono' hm hle

theorem actualSU2HeightWeightedIntegrable (F : SphereMetric (QIndex 1)) (θ : ℝ) :
    IntervalIntegrable (fun z => su2CylinderSupport F (θ,z)*su2CylinderDHeight F θ z) volume (-1) 1 := by
  let H := fun z => su2CylinderSupport F (θ,z)
  have hc := actualSU2CylinderSupportContinuousHeight F θ
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn (⟨0,by norm_num⟩ : (Icc (-1:ℝ) 1).Nonempty) hc.abs
  let C := |H z|
  have hC : 0≤C := abs_nonneg _
  obtain ⟨M,hM,hbound⟩ := actualSU2HeightDerivativeBound F
  have hI : IntervalIntegrable (fun z => (C*M)*(Real.sqrt (1-z^2))⁻¹) volume (-1) 1 :=
    arcsineEnvelopeIntegrable.const_mul (C*M)
  have hlen : (-1:ℝ)≤1 := by norm_num
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hlen] at hI ⊢
  have hci := hc.mono Ioo_subset_Icc_self
  have hm := (hci.mul (actualSU2CylinderHeightContinuousInterior F θ)).aestronglyMeasurable (μ := volume) measurableSet_Ioo
  have hle : (fun z => ‖H z*su2CylinderDHeight F θ z‖) ≤ᵐ[volume.restrict (Ioo (-1:ℝ) 1)]
      (fun z => (C*M)*(Real.sqrt (1-z^2))⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    rw [Real.norm_eq_abs,abs_mul]
    have h := hbound θ z hz.1 hz.2
    have hC' : |H z|≤C := hmax ⟨hz.1.le,hz.2.le⟩
    calc
      _ ≤ C*(M*(Real.sqrt (1-z^2))⁻¹) :=
        mul_le_mul hC' h (abs_nonneg _) hC
      _ = _ := by ring
  exact hI.mono' hm hle

theorem actualSU2HeightEndpointIntegralFull (F : SphereMetric (QIndex 1)) (θ : ℝ) :
    (∫ z in (-1:ℝ)..1, su2CylinderDHeight F θ z)=bodySupport F su2North-bodySupport F su2South ∧
    (∫ z in (-1:ℝ)..1, su2CylinderSupport F (θ,z)*su2CylinderDHeight F θ z)=
      ((bodySupport F su2North)^2-(bodySupport F su2South)^2)/2 :=
  actualSU2HeightEndpointIntegrals F θ (actualSU2HeightDerivativeIntegrable F θ)
    (actualSU2HeightWeightedIntegrable F θ)

theorem actualSU2PolarDoubleEndpointIntegrals (F : SphereMetric (QIndex 1)) :
    (∫ θ in (0:ℝ)..(2*Real.pi), ∫ z in (-1:ℝ)..1, su2CylinderDHeight F θ z)=
      2*Real.pi*(bodySupport F su2North-bodySupport F su2South) ∧
    (∫ θ in (0:ℝ)..(2*Real.pi), ∫ z in (-1:ℝ)..1,
        su2CylinderSupport F (θ,z)*su2CylinderDHeight F θ z)=
      Real.pi*((bodySupport F su2North)^2-(bodySupport F su2South)^2) := by
  have he1 := funext (fun θ => (actualSU2HeightEndpointIntegralFull F θ).1)
  have he2 := funext (fun θ => (actualSU2HeightEndpointIntegralFull F θ).2)
  constructor
  · rw [he1,intervalIntegral.integral_const]
    simp
  · rw [he2,intervalIntegral.integral_const]
    simp
    ring

end
end HomogeneousRanders
