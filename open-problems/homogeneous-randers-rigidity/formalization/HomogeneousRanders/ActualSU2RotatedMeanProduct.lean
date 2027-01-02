import HomogeneousRanders.ActualSU2LongitudeIncrementConstant

/-! Integration in the actual rotated axis. The same polar
product measure and arcsine bound give absolute integrability of
both meridian terms. Fubini and the real endpoint formulas give
the exact two right-hand sides of the mean argument. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff Interval
open Filter Topology Set MeasureTheory

theorem actualSU2RotatedMeanProductContinuous (F : SphereMetric (QIndex 1))
    (e f n : Vec (Fin 3)) (he : dot e e=1) (hf : dot f f=1) (hn : dot n n=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0) :
    let S := Ioo (0:ℝ) (2*Real.pi) ×ˢ Ioo (-1:ℝ) 1
    ContinuousOn (Function.uncurry (su2RotatedSupport F e f n)) S ∧
    ContinuousOn (Function.uncurry (su2RotatedHeightPartial F e f n)) S := by
  let R := (su2FrameRotation e f n).toContinuousLinearMap
  constructor
  · intro q hq
    have hd := (su2CylinderDirectionSmooth q.1 q.2 hq.2.1 hq.2.2).continuousAt
    have hv : dot (R (bodyDirection q.1 q.2)) (R (bodyDirection q.1 q.2))=1 :=
      (su2FrameRotationPair e f n he hf hn hef hne hnf _ _).trans
        (su2BodyDirectionUnit q.1 q.2 hq.2.1 hq.2.2)
    have hR := R.continuous.continuousAt.comp hd
    have hh := (actualSU2BodySupportSmooth F _ hv).continuousAt.comp (f := fun p : ℝ×ℝ => R (bodyDirection p.1 p.2)) hR
    exact hh.continuousWithinAt
  · intro q hq
    let v := R (bodyDirection q.1 q.2)
    have hv : dot v v=1 :=
      (su2FrameRotationPair e f n he hf hn hef hne hnf _ _).trans
        (su2BodyDirectionUnit q.1 q.2 hq.2.1 hq.2.2)
    have hs := actualSU2BodySupportSmooth F v hv
    have hg : ContDiffAt ℝ ∞ (su2BodyGrad F) v :=
      (roundGradientLinear (ι:=Fin 3)).toContinuousLinearMap.contDiff.contDiffAt.comp _
        (hs.fderiv_right (by simp))
    have hd := (su2CylinderDirectionSmooth q.1 q.2 hq.2.1 hq.2.2).continuousAt
    have hg' := hg.continuousAt.comp (R.continuous.continuousAt.comp hd)
    have hr : ContinuousAt (fun s : ℝ×ℝ => Real.sqrt (1-s.2^2)) q := by fun_prop
    have hp : 0<1-q.2^2 := by nlinarith [hq.2.1,hq.2.2]
    have hW : ContinuousAt (fun s : ℝ×ℝ => su2BodyHeight s.1 s.2) q := by
      apply continuousAt_pi.2
      intro i
      fin_cases i
      · exact ((continuous_snd.continuousAt.neg.div hr (ne_of_gt (Real.sqrt_pos.mpr hp)))).mul
          (Real.continuous_cos.continuousAt.comp continuous_fst.continuousAt)
      · exact ((continuous_snd.continuousAt.neg.div hr (ne_of_gt (Real.sqrt_pos.mpr hp)))).mul
          (Real.continuous_sin.continuousAt.comp continuous_fst.continuousAt)
      · exact continuousAt_const
    have hW' := R.continuous.continuousAt.comp hW
    unfold Function.uncurry su2RotatedHeightPartial dot
    have h := continuousAt_pi.mp hg'
    have h' := continuousAt_pi.mp hW'
    simp only [Fin.sum_univ_three]
    have hh := ((h 0).mul (h' 0)).add ((h 1).mul (h' 1))
    exact (hh.add ((h 2).mul (h' 2))).continuousWithinAt

theorem actualSU2RotatedMeanProductIntegrable (F : SphereMetric (QIndex 1))
    (e f n : Vec (Fin 3)) (he : dot e e=1) (hf : dot f f=1) (hn : dot n n=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0) :
    Integrable (Function.uncurry (su2RotatedSupport F e f n)) su2PolarProductMeasure ∧
    Integrable (Function.uncurry (su2RotatedHeightPartial F e f n)) su2PolarProductMeasure ∧
    Integrable (fun p : ℝ×ℝ => su2RotatedSupport F e f n p.1 p.2*
      su2RotatedHeightPartial F e f n p.1 p.2) su2PolarProductMeasure := by
  obtain ⟨hc,hd⟩ := actualSU2RotatedMeanProductContinuous F e f n he hf hn hef hne hnf
  obtain ⟨C,hC,hCB⟩ := actualSU2SupportBound F
  obtain ⟨M,hM,hMB⟩ := actualSU2RotatedHeightBound F e f n he hf hn hef hne hnf
  have hb : ∀ θ z, -1<z → z<1 → |su2RotatedSupport F e f n θ z|≤C := by
    intro θ z hz hz'
    exact hCB _ ((su2FrameRotationPair e f n he hf hn hef hne hnf _ _).trans
      (su2BodyDirectionUnit θ z hz hz'))
  refine ⟨su2PolarIntegralEnvelope _ hc C 0 (fun θ z h h' => by simpa using hb θ z h h'),
    su2PolarIntegralEnvelope _ hd 0 M (fun θ z h h' => by simpa using hMB θ z h h'),?_⟩
  apply su2PolarIntegralEnvelope _ (hc.mul hd) 0 (C*M)
  intro θ z hz hz'
  rw [abs_mul,zero_add]
  calc
    _ ≤ C*(M*(Real.sqrt (1-z^2))⁻¹) :=
      mul_le_mul (hb θ z hz hz') (hMB θ z hz hz') (abs_nonneg _) hC
    _ = _ := by ring

theorem su2PolarThetaMass :
    (∫ _ : ℝ, (1:ℝ) ∂su2PolarThetaMeasure)=2*Real.pi := by
  rw [su2ThetaMeasureIntegralEqInterval,intervalIntegral.integral_const]
  simp

theorem su2PolarProductMass :
    (∫ _ : ℝ×ℝ, (1:ℝ) ∂su2PolarProductMeasure)=4*Real.pi := by
  have hI : Integrable (fun _ : ℝ×ℝ => (1:ℝ)) su2PolarProductMeasure := by unfold su2PolarProductMeasure; exact integrable_const _
  rw [show su2PolarProductMeasure=su2PolarThetaMeasure.prod su2PolarHeightMeasure from rfl,
    integral_prod _ hI]
  have h : (∫ _ : ℝ, (1:ℝ) ∂su2PolarHeightMeasure)=2 := by
    rw [su2HeightMeasureIntegralEqInterval,intervalIntegral.integral_const]
    norm_num
  simp_rw [h]
  rw [su2ThetaMeasureIntegralEqInterval,intervalIntegral.integral_const]
  simp
  ring

theorem actualSU2RotatedMeanProductEndpoint (F : SphereMetric (QIndex 1))
    (e f n : Vec (Fin 3)) (he : dot e e=1) (hf : dot f f=1) (hn : dot n n=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0) :
    (∫ p, su2RotatedHeightPartial F e f n p.1 p.2 ∂su2PolarProductMeasure)=
      2*Real.pi*(bodySupport F n-bodySupport F (-n)) ∧
    (∫ p, su2RotatedSupport F e f n p.1 p.2*su2RotatedHeightPartial F e f n p.1 p.2
      ∂su2PolarProductMeasure)=
      Real.pi*((bodySupport F n)^2-(bodySupport F (-n))^2) := by
  obtain ⟨_,hI,hIh⟩ := actualSU2RotatedMeanProductIntegrable F e f n he hf hn hef hne hnf
  change Integrable (fun p : ℝ×ℝ => su2RotatedHeightPartial F e f n p.1 p.2) su2PolarProductMeasure at hI
  constructor
  · rw [show su2PolarProductMeasure=su2PolarThetaMeasure.prod su2PolarHeightMeasure from rfl,
      integral_prod _ hI]
    have heq : ∀ θ, (∫ z, su2RotatedHeightPartial F e f n θ z ∂su2PolarHeightMeasure)=
      bodySupport F n-bodySupport F (-n) := by
      intro θ
      rw [su2HeightMeasureIntegralEqInterval]
      exact (actualSU2RotatedPolarHeightIntegrals F e f n he hf hn hef hne hnf θ).1
    simp_rw [heq]
    rw [su2ThetaMeasureIntegralEqInterval,intervalIntegral.integral_const]
    simp
  · rw [show su2PolarProductMeasure=su2PolarThetaMeasure.prod su2PolarHeightMeasure from rfl,
      integral_prod _ hIh]
    have heq : ∀ θ, (∫ z, su2RotatedSupport F e f n θ z*
        su2RotatedHeightPartial F e f n θ z ∂su2PolarHeightMeasure)=
      ((bodySupport F n)^2-(bodySupport F (-n))^2)/2 := by
      intro θ
      rw [su2HeightMeasureIntegralEqInterval]
      exact (actualSU2RotatedPolarHeightIntegrals F e f n he hf hn hef hne hnf θ).2
    simp_rw [heq]
    rw [su2ThetaMeasureIntegralEqInterval,intervalIntegral.integral_const]
    simp
    ring

end
end HomogeneousRanders
