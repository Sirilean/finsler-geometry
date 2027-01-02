import HomogeneousRanders.ActualSU2AreaFlowAveraging
import HomogeneousRanders.SU2GlobalAreaMeasure

/-! Register the independent global cylinder area construction
to the actual product measure used in the trace formulas. The
original orbitwise square-root determinant estimate then gives
its global area lower bound by genuine Fubini and conservation. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped Interval
open Filter Topology Set MeasureTheory

theorem actualSU2StandardAreaMap :
    MeasurePreserving su2HamiltonCylinderBodyTotal su2PolarProductMeasure su2ActualSphereArea := by
  refine ⟨su2HamiltonCylinderBodyTotalMeasurable,?_⟩
  unfold su2ActualSphereArea
  rw [su2ActualFundamentalProductMeasure]
  rfl

instance : IsFiniteMeasure su2ActualSphereArea := by
  have h := actualSU2StandardAreaMap.map_eq
  rw [←h]
  letI : IsFiniteMeasure su2PolarProductMeasure := by unfold su2PolarProductMeasure; infer_instance
  infer_instance

theorem actualSU2GlobalFlowPreserving (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3) (t : ℝ) :
    MeasurePreserving (actualSU2BodyFlow F hF hAtlas t) su2ActualSphereArea su2ActualSphereArea := by
  obtain ⟨L,hL⟩ := su2ActualBodyFlowLipschitz F hF hAtlas t
  refine ⟨hL.continuous.measurable,?_⟩
  by_cases ht : 0≤t
  · exact su2ActualSphereAreaPreserved F hF hAtlas t ht
  · have hp := su2ActualSphereAreaPreserved F hF hAtlas (-t) (by linarith)
    obtain ⟨M,hM⟩ := su2ActualBodyFlowLipschitz F hF hAtlas (-t)
    have he : (actualSU2BodyFlow F hF hAtlas t) ∘ (actualSU2BodyFlow F hF hAtlas (-t))=id := by
      funext n
      rw [Function.comp_apply,←actualSU2BodyFlowAdd F hF hAtlas (-t) t n,
        neg_add_cancel,actualSU2BodyFlowZero]
      rfl
    calc
      _ = Measure.map (actualSU2BodyFlow F hF hAtlas t)
          (Measure.map (actualSU2BodyFlow F hF hAtlas (-t)) su2ActualSphereArea) := congrArg _ hp.symm
      _ = Measure.map ((actualSU2BodyFlow F hF hAtlas t) ∘
          (actualSU2BodyFlow F hF hAtlas (-t))) su2ActualSphereArea :=
        Measure.map_map hL.continuous.measurable hM.continuous.measurable
      _ = su2ActualSphereArea := by rw [he,Measure.map_id]

theorem actualSU2SphereAreaMass :
    (∫ _ : SU2BodySphere, (1:ℝ) ∂su2ActualSphereArea)=4*Real.pi := by
  rw [←actualPreservingIntegralComp su2PolarProductMeasure su2ActualSphereArea
    su2HamiltonCylinderBodyTotal actualSU2StandardAreaMap (fun _ => 1) measurable_const]
  exact su2PolarProductMass

theorem actualSU2SphereSupportMeasurable (F : SphereMetric (QIndex 1)) :
    Measurable (fun n : SU2BodySphere => bodySupport F n.val) := by
  apply Continuous.measurable
  apply continuous_iff_continuousAt.mpr
  intro n
  exact (actualSU2BodySupportSmooth F n.val n.property).continuousAt.comp
    continuous_subtype_val.continuousAt

theorem actualSU2SphereDetSqrtMeasurable (F : SphereMetric (QIndex 1)) :
    Measurable (fun n : SU2BodySphere => Real.sqrt (su2AmbientHessianDet F n.val)) := by
  apply Continuous.measurable
  exact continuousOn_iff_continuous_restrict.mp (Real.continuous_sqrt.comp_continuousOn
    (su2AmbientHessianDetContinuousOnSphere F))

theorem actualSU2GlobalSupportArea (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) :
    (∫ n, bodySupport F n.val ∂su2ActualSphereArea)=bodyAreaIntegral F := by
  rw [←actualPreservingIntegralComp su2PolarProductMeasure su2ActualSphereArea
    su2HamiltonCylinderBodyTotal actualSU2StandardAreaMap
      (fun n => bodySupport F n.val) (actualSU2SphereSupportMeasurable F)]
  have h : (fun q => bodySupport F (su2HamiltonCylinderBodyTotal q).val)=ᵐ[su2PolarProductMeasure]
      su2CylinderSupport F := by
    filter_upwards [su2PolarProductEventuallyInterior] with q hq
    have hq' : q∈su2HamiltonCylinderStrip := hq.2
    simp [su2HamiltonCylinderBodyTotal,hq',su2CylinderSupport,su2HamiltonCylinderPoint]
  rw [integral_congr_ae h]
  exact actualSU2PolarSupportIntegral F hF

theorem actualSU2GlobalDetArea (F : SphereMetric (QIndex 1)) :
    (∫ n, Real.sqrt (su2AmbientHessianDet F n.val) ∂su2ActualSphereArea)=
    ∫ q, Real.sqrt (su2AmbientHessianDet F (bodyDirection q.1 q.2)) ∂su2PolarProductMeasure := by
  rw [←actualPreservingIntegralComp su2PolarProductMeasure su2ActualSphereArea
      su2HamiltonCylinderBodyTotal actualSU2StandardAreaMap
      (fun n => Real.sqrt (su2AmbientHessianDet F n.val)) (actualSU2SphereDetSqrtMeasurable F)]
  apply integral_congr_ae
  filter_upwards [su2PolarProductEventuallyInterior] with q hq
  have hq' : q∈su2HamiltonCylinderStrip := hq.2
  simp [su2HamiltonCylinderBodyTotal,hq',su2HamiltonCylinderPoint]

theorem actualSU2GlobalDetIntegrable (F : SphereMetric (QIndex 1)) :
    Integrable (fun n => Real.sqrt (su2AmbientHessianDet F n.val)) su2ActualSphereArea := by
  apply (actualPreservingIntegrableComp su2PolarProductMeasure su2ActualSphereArea
    su2HamiltonCylinderBodyTotal actualSU2StandardAreaMap
    (fun n => Real.sqrt (su2AmbientHessianDet F n.val)) (actualSU2SphereDetSqrtMeasurable F)).mp
  apply (actualSU2GlobalDetSqrtPolarIntegrable F).congr
  filter_upwards [su2PolarProductEventuallyInterior] with q hq
  have hq' : q∈su2HamiltonCylinderStrip := hq.2
  simp [su2HamiltonCylinderBodyTotal,hq',su2HamiltonCylinderPoint]

theorem actualSU2IntegratedInvariantOrbitLower (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hN : NormalizedScalar F) :
    4*Real.pi≤∫ q, Real.sqrt (su2AmbientHessianDet F (bodyDirection q.1 q.2)) ∂su2PolarProductMeasure := by
  let g := fun n : SU2BodySphere => Real.sqrt (su2AmbientHessianDet F n.val)
  let A := fun n : SU2BodySphere => ∫ t in (0:ℝ)..Real.pi,
    g (actualSU2BodyFlow F hF hN.1.1 t n)
  have hI := actualSU2GlobalDetIntegrable F
  have hg := actualSU2SphereDetSqrtMeasurable F
  have hpres := actualSU2GlobalFlowPreserving F hF hN.1.1
  have hav := actualSU2FlowAverageIntegral F hF hN.1.1 su2ActualSphereArea hpres g hg hI
  have hA : Integrable A su2ActualSphereArea := by
    let G := fun p : ℝ×SU2BodySphere => g (actualSU2BodyFlow F hF hN.1.1 p.1 p.2)
    have hG : Measurable G := hg.comp (su2ActualBodyFlowJointMeasurable F hF hN.1.1)
    have hi : Integrable G (su2FlowTimeMeasure.prod su2ActualSphereArea) := by
      apply (integrable_prod_iff hG.aestronglyMeasurable).mpr
      constructor
      · exact Eventually.of_forall (fun t =>
          (actualPreservingIntegrableComp _ _ _ (hpres t) g hg).mpr hI)
      · have he : (fun t => ∫ n, ‖G (t,n)‖ ∂su2ActualSphereArea)=
          (fun _ : ℝ => ∫ n, ‖g n‖ ∂su2ActualSphereArea) := by
          funext t
          exact actualPreservingIntegralComp _ _ _ (hpres t) (fun n => ‖g n‖) hg.norm
        rw [he]
        exact integrable_const _
    have hh := hi.integral_prod_right
    have he : A=(fun n => ∫ t, G (t,n) ∂su2FlowTimeMeasure) := by
      funext n
      exact (su2FlowTimeIntegral (fun t => G (t,n))).symm
    rw [he]
    exact hh
  have hpoint : ∀ n, Real.pi≤A n := by
    intro n
    have h := actualSU2InvariantOrbitAreaLower F hF hN n
    change 1≤1/Real.pi*A n at h
    have hh := mul_le_mul_of_nonneg_left h Real.pi_pos.le
    have hπ : Real.pi*(1/Real.pi*A n)=A n := by field_simp [ne_of_gt Real.pi_pos]
    rwa [hπ,mul_one] at hh
  have hi := integral_mono (integrable_const Real.pi) hA hpoint
  have hm : (∫ _ : SU2BodySphere, Real.pi ∂su2ActualSphereArea)=Real.pi*(4*Real.pi) := by
    rw [show (fun _ : SU2BodySphere => Real.pi)=(fun _ => Real.pi*1) from by ext;ring,
      integral_const_mul,actualSU2SphereAreaMass]
  rw [hm,hav] at hi
  rw [←actualSU2GlobalDetArea F]
  exact le_of_mul_le_mul_left hi Real.pi_pos

end
end HomogeneousRanders
