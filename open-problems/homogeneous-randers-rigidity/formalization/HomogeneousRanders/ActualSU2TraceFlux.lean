import HomogeneousRanders.ActualSU2TraceBounds

/-! The trace is the actual divergence of the support's coordinate
gradient plus twice the support. The angular flux cancels
periodically, and the meridian flux tends to zero at both poles. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff Interval BigOperators
open Filter Topology Set MeasureTheory

theorem su2CylinderBodyDirectionPeriodic (θ z : ℝ) :
    bodyDirection (θ+2*Real.pi) z=bodyDirection θ z := by
  funext i
  fin_cases i <;> simp [bodyDirection,Real.cos_add_two_pi,Real.sin_add_two_pi]

theorem su2CylinderBodyThetaPeriodic (θ z : ℝ) :
    su2BodyTheta (θ+2*Real.pi) z=su2BodyTheta θ z := by
  funext i
  fin_cases i <;> simp [su2BodyTheta,Real.cos_add_two_pi,Real.sin_add_two_pi]

theorem su2CylinderThetaReadoutPeriodic (F : SphereMetric (QIndex 1))
    (θ z : ℝ) (hz : -1<z) (hz' : z<1) :
    su2CylinderDTheta F (θ+2*Real.pi) z=su2CylinderDTheta F θ z := by
  rw [(su2CylinderPartialReadouts F _ z hz hz').1,
    (su2CylinderPartialReadouts F θ z hz hz').1,
    su2CylinderBodyDirectionPeriodic,su2CylinderBodyThetaPeriodic]

set_option maxHeartbeats 700000 in
theorem su2CylinderThetaSecondHasDerivAt (F : SphereMetric (QIndex 1))
    (θ z : ℝ) (hz : -1<z) (hz' : z<1) :
    HasDerivAt (fun a => su2CylinderDTheta F a z)
      (deriv (fun a => su2CylinderDTheta F a z) θ) θ := by
  have hs := su2CylinderSupportSmooth F θ z hz hz'
  have hD := (hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hline : HasDerivAt (fun a : ℝ => (a,z)) (1,0) θ :=
    (hasDerivAt_id θ).prodMk (hasDerivAt_const θ z)
  have h := (hD.hasFDerivAt.comp_hasDerivAt θ hline).clm_apply
    (hasDerivAt_const θ ((1:ℝ),(0:ℝ)))
  exact h.differentiableAt.hasDerivAt

theorem su2CylinderHeightSecondHasDerivAt (F : SphereMetric (QIndex 1))
    (θ z : ℝ) (hz : -1<z) (hz' : z<1) :
    HasDerivAt (fun b => su2CylinderDHeight F θ b)
      (deriv (fun b => su2CylinderDHeight F θ b) z) z := by
  have hs := su2CylinderSupportSmooth F θ z hz hz'
  have hD := (hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hline : HasDerivAt (fun b : ℝ => (θ,b)) (0,1) z :=
    (hasDerivAt_const z θ).prodMk (hasDerivAt_id z)
  have h := (hD.hasFDerivAt.comp_hasDerivAt z hline).clm_apply
    (hasDerivAt_const z ((0:ℝ),(1:ℝ)))
  exact h.differentiableAt.hasDerivAt

set_option maxHeartbeats 800000 in
theorem actualSU2AngularTermIntegralZero (F : SphereMetric (QIndex 1))
    (z : ℝ) (hz : -1<z) (hz' : z<1) :
    (∫ θ in (0:ℝ)..(2*Real.pi), su2AngularLaplaceTerm F θ z)=0 := by
  let a := fun θ => (1-z^2)⁻¹*su2CylinderDTheta F θ z
  have hd : ∀ θ, HasDerivAt a (su2AngularLaplaceTerm F θ z) θ :=
    fun θ => (su2CylinderThetaSecondHasDerivAt F θ z hz hz').const_mul _
  have hc : Continuous a := continuous_iff_continuousAt.mpr (fun θ => (hd θ).continuousAt)
  have hD : Continuous (fun θ => su2AngularLaplaceTerm F θ z) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    have hs := su2CylinderSupportSmooth F θ z hz hz'
    have hB := (hs.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
    have hq : ContinuousAt (fun q : ℝ => (q,z)) θ := by fun_prop
    have h1 := (hB.continuousAt.comp (f := fun q : ℝ => (q,z)) hq).clm_apply
      (continuousAt_const : ContinuousAt (fun _ : ℝ => ((1:ℝ),(0:ℝ))) θ)
    have h2 := h1.clm_apply
      (continuousAt_const : ContinuousAt (fun _ : ℝ => ((1:ℝ),(0:ℝ))) θ)
    have hder : ∀ t, deriv (fun b => su2CylinderDTheta F b z) t=
        ((fderiv ℝ (fderiv ℝ (su2CylinderSupport F)) (t,z)) (1,0)) (1,0) := by
      intro t
      have hh := ((su2CylinderSupportSmooth F t z hz hz').fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
      have hp : HasDerivAt (fun b : ℝ => (b,z)) (1,0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
      have hx := ((hh.hasFDerivAt.comp_hasDerivAt t hp).clm_apply
        (hasDerivAt_const t ((1:ℝ),(0:ℝ)))).deriv
      simp only [map_zero,add_zero] at hx
      exact hx
    unfold su2AngularLaplaceTerm
    simp_rw [hder]
    exact h2.const_mul _
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (by positivity : (0:ℝ)<2*Real.pi) (fun θ hθ => hd θ)
    (hD.intervalIntegrable _ _)
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [hI]
  unfold a
  have h := su2CylinderThetaReadoutPeriodic F 0 z hz hz'
  rw [zero_add] at h
  rw [h,sub_self]

theorem actualSU2MeridianFluxDerivative (F : SphereMetric (QIndex 1))
    (θ z : ℝ) (hz : -1<z) (hz' : z<1) :
    HasDerivAt (su2MeridianFlux F θ)
      ((1-z^2)*deriv (fun b => su2CylinderDHeight F θ b) z-
        2*z*su2CylinderDHeight F θ z) z := by
  have h := ((hasDerivAt_const z (1:ℝ)).sub ((hasDerivAt_id z).pow 2)).mul
    (su2CylinderHeightSecondHasDerivAt F θ z hz hz')
  convert h using 1; simp only [Pi.sub_apply,Pi.pow_apply,id_eq]; ring

theorem actualSU2TraceFluxIdentity (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (θ z : ℝ) (hz : -1<z) (hz' : z<1) :
    su2CoordinateTrace F θ z=
      su2AngularLaplaceTerm F θ z+deriv (su2MeridianFlux F θ) z+
        2*bodySupport F (bodyDirection θ z) := by
  have hr := Real.sq_sqrt (show 0≤1-z^2 by nlinarith)
  unfold su2CoordinateTrace su2AngularLaplaceTerm
  rw [actualSU2BodyTraceIdentity F hF θ z hz hz',hr,
    (actualSU2MeridianFluxDerivative F θ z hz hz').deriv]
  ring

theorem actualSU2MeridianFluxBound (F : SphereMetric (QIndex 1)) :
    ∃ M : ℝ, 0≤M ∧ ∀ θ z, -1<z → z<1 →
      |su2MeridianFlux F θ z|≤M*Real.sqrt (1-z^2) := by
  obtain ⟨M,hM,hbound⟩ := actualSU2HeightDerivativeBound F
  refine ⟨M,hM,?_⟩
  intro θ z hz hz'
  have hp : 0<1-z^2 := by nlinarith
  let r := Real.sqrt (1-z^2)
  have hr : 0<r := Real.sqrt_pos.mpr hp
  have hr2 : r^2=1-z^2 := Real.sq_sqrt hp.le
  unfold su2MeridianFlux
  rw [abs_mul,abs_of_pos hp]
  calc
    _ ≤ (1-z^2)*(M*r⁻¹) := mul_le_mul_of_nonneg_left (hbound θ z hz hz') hp.le
    _ = _ := by rw [←hr2,Real.sqrt_sq hr.le]; field_simp [ne_of_gt hr]

theorem actualSU2MeridianFluxEndpoint (F : SphereMetric (QIndex 1))
    (θ b : ℝ) (hb : b=-1 ∨ b=1) :
    Tendsto (su2MeridianFlux F θ) (nhdsWithin b (Ioo (-1:ℝ) 1)) (nhds 0) := by
  obtain ⟨M,hM,hbound⟩ := actualSU2MeridianFluxBound F
  let p := fun z : ℝ => M*Real.sqrt (1-z^2)
  have hp : Continuous p := by unfold p; fun_prop
  have hpb : p b=0 := by rcases hb with rfl|rfl <;> simp [p]
  have hlim : Tendsto p (nhdsWithin b (Ioo (-1:ℝ) 1)) (nhds 0) := by
    rw [←hpb]
    exact hp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hle : ∀ᶠ z in nhdsWithin b (Ioo (-1:ℝ) 1), ‖su2MeridianFlux F θ z‖≤p z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [Real.norm_eq_abs]
    exact hbound θ z hz.1 hz.2
  exact squeeze_zero_norm' hle hlim

end
end HomogeneousRanders
