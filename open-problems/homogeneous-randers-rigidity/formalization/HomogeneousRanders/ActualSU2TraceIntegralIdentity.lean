import HomogeneousRanders.ActualSU2TraceIntegral

/-! The two flux integrals vanish with exact product measure Fubini,
not by assuming the trace integral identity. This is the actual
integration by parts in the original body area coordinates. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped Interval
open Filter Topology Set MeasureTheory

theorem su2ThetaMeasureIntegralEqInterval (f : ℝ → ℝ) :
    (∫ x, f x ∂su2PolarThetaMeasure)=(∫ x in (0:ℝ)..(2*Real.pi), f x) := by
  unfold su2PolarThetaMeasure
  rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*Real.pi),
    integral_Ioc_eq_integral_Ioo]

theorem su2HeightMeasureIntegralEqInterval (f : ℝ → ℝ) :
    (∫ x, f x ∂su2PolarHeightMeasure)=(∫ x in (-1:ℝ)..1, f x) := by
  unfold su2PolarHeightMeasure
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),
    integral_Ioc_eq_integral_Ioo]

theorem actualSU2PolarSupportIntegral (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) :
    (∫ q, su2CylinderSupport F q ∂su2PolarProductMeasure)=bodyAreaIntegral F := by
  obtain ⟨_,_,hI,_⟩ := actualSU2PolarTermsIntegrable F hF
  rw [show su2PolarProductMeasure=su2PolarThetaMeasure.prod su2PolarHeightMeasure from rfl,
    integral_prod_symm _ hI]
  unfold bodyAreaIntegral
  rw [su2HeightMeasureIntegralEqInterval]
  congr 1
  funext z
  exact su2ThetaMeasureIntegralEqInterval _

theorem actualSU2PolarAngularIntegralZero (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) :
    (∫ q, su2AngularLaplaceTerm F q.1 q.2 ∂su2PolarProductMeasure)=0 := by
  obtain ⟨_,ha,_,_⟩ := actualSU2PolarTermsIntegrable F hF
  change Integrable (fun q : ℝ × ℝ => su2AngularLaplaceTerm F q.1 q.2) su2PolarProductMeasure at ha
  rw [show su2PolarProductMeasure=su2PolarThetaMeasure.prod su2PolarHeightMeasure from rfl,
    integral_prod_symm _ ha]
  have he : (fun z => ∫ θ, su2AngularLaplaceTerm F θ z ∂su2PolarThetaMeasure)
    =ᵐ[su2PolarHeightMeasure] (fun _ => (0:ℝ)) := by
    have hmem : ∀ᵐ z ∂su2PolarHeightMeasure, z∈ Ioo (-1:ℝ) 1 :=
      ae_restrict_mem measurableSet_Ioo
    filter_upwards [hmem] with z hz
    rw [su2ThetaMeasureIntegralEqInterval]
    exact actualSU2AngularTermIntegralZero F z hz.1 hz.2
  rw [integral_congr_ae he]
  simp

theorem actualSU2PolarMeridianIntegralZero (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) :
    (∫ q, deriv (su2MeridianFlux F q.1) q.2 ∂su2PolarProductMeasure)=0 := by
  obtain ⟨_,_,_,hm⟩ := actualSU2PolarTermsIntegrable F hF
  rw [show su2PolarProductMeasure=su2PolarThetaMeasure.prod su2PolarHeightMeasure from rfl,
    integral_prod _ hm]
  have hI : ∀ᵐ θ ∂su2PolarThetaMeasure, Integrable
      (fun z => deriv (su2MeridianFlux F θ) z) su2PolarHeightMeasure :=
    hm.prod_right_ae
  have he : (fun θ => ∫ z, deriv (su2MeridianFlux F θ) z ∂su2PolarHeightMeasure)
    =ᵐ[su2PolarThetaMeasure] (fun _ => (0:ℝ)) := by
    filter_upwards [hI] with θ hθ
    rw [su2HeightMeasureIntegralEqInterval]
    have hθ' : IntervalIntegrable (fun z => deriv (su2MeridianFlux F θ) z)
      volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1:ℝ)≤1)]
      exact hθ
    have hd : ∀ z∈Ioo (-1:ℝ) 1, HasDerivAt (su2MeridianFlux F θ)
        (deriv (su2MeridianFlux F θ) z) z :=
      fun z hz => (actualSU2MeridianFluxDerivative F θ z hz.1 hz.2).differentiableAt.hasDerivAt
    have hlo := actualSU2MeridianFluxEndpoint F θ (-1) (Or.inl rfl)
    have hhi := actualSU2MeridianFluxEndpoint F θ 1 (Or.inr rfl)
    rw [nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (-1:ℝ)<1)] at hlo
    rw [nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (-1:ℝ)<1)] at hhi
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
      (by norm_num : (-1:ℝ)<1) hd hθ'
      hlo hhi
    simpa using hi
  rw [integral_congr_ae he]
  simp

theorem actualSU2TraceIntegralTwiceSupport (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) :
    (∫ q, su2CoordinateTrace F q.1 q.2 ∂su2PolarProductMeasure)=
      2*bodyAreaIntegral F := by
  obtain ⟨ht,ha,hh,hm⟩ := actualSU2PolarTermsIntegrable F hF
  have he : (fun q : ℝ×ℝ => su2CoordinateTrace F q.1 q.2)
    =ᵐ[su2PolarProductMeasure]
      (fun q => su2AngularLaplaceTerm F q.1 q.2+deriv (su2MeridianFlux F q.1) q.2+
        2*su2CylinderSupport F q) := by
    filter_upwards [su2PolarProductEventuallyInterior] with q hq
    exact actualSU2TraceFluxIdentity F hF q.1 q.2 hq.2.1 hq.2.2
  change Integrable (fun q : ℝ × ℝ => su2AngularLaplaceTerm F q.1 q.2) su2PolarProductMeasure at ha
  rw [integral_congr_ae he]
  refine (integral_add (ha.add hm) (hh.const_mul 2)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add ha hm,actualSU2PolarAngularIntegralZero F hF,
    actualSU2PolarMeridianIntegralZero F hF,integral_const_mul,
    actualSU2PolarSupportIntegral F hF]
  ring

end
end HomogeneousRanders
