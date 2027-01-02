import HomogeneousRanders.ActualSU2InvariantOrbitArea
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The genuine two-dimensional trace/determinant equality
is exact in the actual physical normal plane. A global
integral lower bound for square-root determinant and the
original support mean force this equality everywhere;
the final support conclusion then follows. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped Interval ContDiff
open Filter Topology Set MeasureTheory

def su2GlobalTraceGap (F : SphereMetric (QIndex 1)) (n : Vec (Fin 3)) : ℝ :=
  su2AmbientHessianTrace F n-2*Real.sqrt (su2AmbientHessianDet F n)

theorem actualSU2TraceGapNonnegative (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (n : Vec (Fin 3)) (hn : dot n n=1) :
    0≤su2GlobalTraceGap F n := by
  obtain ⟨e,f,he,hf,hef,hne,hnf,hor⟩ := actualSU2OrientedFrameExists n hn
  let a := su2BodyHessian F n e e
  let b := su2BodyHessian F n e f
  let c := su2BodyHessian F n f f
  have ha : 0<a := actualSU2BodyHessianPositive F hF n e hn hne
    (by intro h; rw [h] at he; simp [dot] at he)
  have hc : 0<c := actualSU2BodyHessianPositive F hF n f hn hnf
    (by intro h; rw [h] at hf; simp [dot] at hf)
  have hd : 0<a*c-b^2 := by
    rw [←su2AmbientDetFrame F hF n e f hn he hf hef hne hnf hor]
    exact actualSU2DetPositiveEverywhere F hF n hn
  have hs := Real.sq_sqrt hd.le
  have hss := Real.sqrt_nonneg (a*c-b^2)
  unfold su2GlobalTraceGap
  rw [su2AmbientTraceFrame F hF n e f hn he hf hef hne hnf hor,
    su2AmbientDetFrame F hF n e f hn he hf hef hne hnf hor]
  change 0≤a+c-2*Real.sqrt (a*c-b^2)
  by_contra! h
  have h1 : 0<2*Real.sqrt (a*c-b^2)-(a+c) := by linarith
  have h2 : 0<2*Real.sqrt (a*c-b^2)+(a+c) := by linarith
  nlinarith [mul_pos h1 h2,sq_nonneg (a-c),sq_nonneg b]

theorem actualSU2TraceGapZeroScalar (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (n : Vec (Fin 3)) (hn : dot n n=1)
    (hzero : su2GlobalTraceGap F n=0) :
    ∃ c : ℝ, ∀ u v, dot n u=0 → dot n v=0 →
      su2BodyHessian F n u v=c*dot u v := by
  obtain ⟨e,f,he,hf,hef,hne,hnf,hor⟩ := actualSU2OrientedFrameExists n hn
  let a := su2BodyHessian F n e e
  let b := su2BodyHessian F n e f
  let c := su2BodyHessian F n f f
  have hd : 0<a*c-b^2 := by
    rw [←su2AmbientDetFrame F hF n e f hn he hf hef hne hnf hor]
    exact actualSU2DetPositiveEverywhere F hF n hn
  have hs := Real.sq_sqrt hd.le
  unfold su2GlobalTraceGap at hzero
  rw [su2AmbientTraceFrame F hF n e f hn he hf hef hne hnf hor,
    su2AmbientDetFrame F hF n e f hn he hf hef hne hnf hor] at hzero
  have heq : a+c=2*Real.sqrt (a*c-b^2) := by linarith
  have heq2 := congrArg (fun x : ℝ => x^2) heq
  have hsq : (a-c)^2+4*b^2=0 := by nlinarith
  have hac : a=c := by nlinarith [sq_nonneg b]
  have hb : b=0 := by nlinarith [sq_nonneg (a-c)]
  refine ⟨a,?_⟩
  intro u v hu hv
  have huv : dot u v=dot e u*dot e v+dot f u*dot f v := by
    conv_lhs => rw [su2OrientedPlaneSpan n e f u hn he hf hef hor hu]
    simp only [dotAddLeft,dotSmulLeft]
  rw [su2HessianFrameExpansion F hF n e f u v hn he hf hef hne hnf hor,huv]
  change a*dot e u*dot e v+b*(dot e u*dot f v+dot f u*dot e v)+
    c*dot f u*dot f v=a*(dot e u*dot e v+dot f u*dot f v)
  rw [hb,←hac]
  ring

theorem su2GlobalTraceGapContinuous (F : SphereMetric (QIndex 1)) :
    ContinuousOn (su2GlobalTraceGap F) su2UnitBodySphere := by
  have htr : ContinuousOn (su2AmbientHessianTrace F) su2UnitBodySphere := by
    intro n hn
    have hs := actualSU2BodySupportSmooth F n hn
    have hB := ((hs.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuousAt
    have h : ∀ i j, ContinuousAt (fun n => su2AmbientHessianEntry F n i j) n :=
      fun i j => (hB.clm_apply continuousAt_const).clm_apply continuousAt_const
    exact (((h 0 0).add (h 1 1)).add (h 2 2)).continuousWithinAt
  exact htr.sub ((continuousOn_const (c := (2:ℝ))).mul ((Real.continuous_sqrt.comp_continuousOn
    (su2AmbientHessianDetContinuousOnSphere F))))

theorem actualSU2CylinderTraceRegistration (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (θ z : ℝ) (hz : -1<z) (hz' : z<1) :
    su2CoordinateTrace F θ z=su2AmbientHessianTrace F (bodyDirection θ z) := by
  let r := Real.sqrt (1-z^2)
  let n := bodyDirection θ z
  let e := r⁻¹ • su2BodyTheta θ z
  let f := r • su2BodyHeight θ z
  obtain ⟨he,hf,hef,hne,hnf,hor⟩ := actualSU2CylinderOrientedFrame θ z hz hz'
  rw [su2AmbientTraceFrame F hF n e f (su2BodyDirectionUnit θ z hz hz') he hf hef hne hnf hor]
  unfold su2CoordinateTrace e f
  rw [su2BodyHessianDoubleScale,su2BodyHessianDoubleScale]
  simp [r,n,pow_two]

theorem actualSU2GlobalDetSqrtPolarIntegrable (F : SphereMetric (QIndex 1)) :
    Integrable (fun q : ℝ×ℝ => Real.sqrt (su2AmbientHessianDet F (bodyDirection q.1 q.2)))
      su2PolarProductMeasure := by
  have hc := Real.continuous_sqrt.comp_continuousOn (su2AmbientHessianDetContinuousOnSphere F)
  obtain ⟨n,hn,hmax⟩ := su2UnitBodySphereCompact.exists_isMaxOn
    (⟨su2North,su2NorthUnit⟩ : su2UnitBodySphere.Nonempty) hc.abs
  have hC : ContinuousOn
      (fun q : ℝ×ℝ => Real.sqrt (su2AmbientHessianDet F (bodyDirection q.1 q.2)))
      (Ioo 0 (2*Real.pi) ×ˢ Ioo (-1) 1) := by
    apply hc.comp
    · intro q hq
      exact (su2CylinderDirectionSmooth q.1 q.2 hq.2.1 hq.2.2).continuousAt.continuousWithinAt
    · intro q hq
      exact su2BodyDirectionUnit q.1 q.2 hq.2.1 hq.2.2
  exact su2PolarIntegralEnvelope _ hC |Real.sqrt (su2AmbientHessianDet F n)| 0
    (fun θ z hz hz' => by simpa using hmax (su2BodyDirectionUnit θ z hz hz'))

theorem actualSU2GapIntegralNonnegative (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F)
    (hmean : bodyAreaIntegral F=4*Real.pi)
    (hlower : 4*Real.pi≤∫ q, Real.sqrt (su2AmbientHessianDet F (bodyDirection q.1 q.2))
      ∂su2PolarProductMeasure) :
    (fun q : ℝ×ℝ => su2GlobalTraceGap F (bodyDirection q.1 q.2))
      =ᵐ[su2PolarProductMeasure] (fun _ => (0:ℝ)) := by
  let d := fun q : ℝ×ℝ => Real.sqrt (su2AmbientHessianDet F (bodyDirection q.1 q.2))
  let g := fun q : ℝ×ℝ => su2GlobalTraceGap F (bodyDirection q.1 q.2)
  obtain ⟨htr,_,_,_⟩ := actualSU2PolarTermsIntegrable F hF
  have hd := actualSU2GlobalDetSqrtPolarIntegrable F
  have hge : (fun q : ℝ×ℝ => su2CoordinateTrace F q.1 q.2-2*d q)=ᵐ[su2PolarProductMeasure] g := by
    filter_upwards [su2PolarProductEventuallyInterior] with q hq
    unfold g su2GlobalTraceGap d
    rw [actualSU2CylinderTraceRegistration F hF q.1 q.2 hq.2.1 hq.2.2]
  have hg : Integrable g su2PolarProductMeasure := (htr.sub (hd.const_mul 2)).congr hge
  have hnon : 0≤ᵐ[su2PolarProductMeasure] g := by
    filter_upwards [su2PolarProductEventuallyInterior] with q hq
    exact actualSU2TraceGapNonnegative F hF _ (su2BodyDirectionUnit q.1 q.2 hq.2.1 hq.2.2)
  have hi : (∫ q, g q ∂su2PolarProductMeasure)=0 := by
    have hp := integral_nonneg_of_ae hnon
    have he := integral_congr_ae hge
    change Integrable (fun q : ℝ × ℝ => su2CoordinateTrace F q.1 q.2) su2PolarProductMeasure at htr
    change Integrable d su2PolarProductMeasure at hd
    rw [integral_sub htr (hd.const_mul 2),integral_const_mul,
      actualSU2TraceIntegralTwiceSupport F hF,hmean] at he
    change 4*Real.pi≤∫ q, d q ∂su2PolarProductMeasure at hlower
    linarith
  exact (integral_eq_zero_iff_of_nonneg_ae hnon hg).mp hi

end
end HomogeneousRanders
