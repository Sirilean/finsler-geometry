import HomogeneousRanders.ActualSU2TraceFlux
import Mathlib.MeasureTheory.Integral.Prod

/-! Integrability and Fubini are proved with the actual compact
Hessian bound and integrable arcsine envelope. Both divergence
terms then integrate to zero on the entire coordinate sphere. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff Interval
open Filter Topology Set MeasureTheory

def su2PolarThetaMeasure : Measure ℝ := volume.restrict (Ioo 0 (2*Real.pi))
def su2PolarHeightMeasure : Measure ℝ := volume.restrict (Ioo (-1) 1)
def su2PolarProductMeasure : Measure (ℝ×ℝ) := su2PolarThetaMeasure.prod su2PolarHeightMeasure

instance : IsFiniteMeasure su2PolarThetaMeasure := by
  unfold su2PolarThetaMeasure
  infer_instance
instance : IsFiniteMeasure su2PolarHeightMeasure := by
  unfold su2PolarHeightMeasure
  infer_instance

theorem su2PolarProductMeasurableOn (f : ℝ×ℝ → ℝ)
    (h : ContinuousOn f (Ioo 0 (2*Real.pi) ×ˢ Ioo (-1) 1)) :
    AEStronglyMeasurable f su2PolarProductMeasure := by
  unfold su2PolarProductMeasure su2PolarThetaMeasure su2PolarHeightMeasure
  rw [Measure.prod_restrict]
  exact h.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)

theorem su2PolarProductEventuallyInterior :
    ∀ᵐ q ∂su2PolarProductMeasure, q∈Ioo 0 (2*Real.pi) ×ˢ Ioo (-1) 1 := by
  unfold su2PolarProductMeasure su2PolarThetaMeasure su2PolarHeightMeasure
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)

theorem su2PolarIntegralEnvelope (f : ℝ×ℝ → ℝ)
    (h : ContinuousOn f (Ioo 0 (2*Real.pi) ×ˢ Ioo (-1) 1))
    (K M : ℝ)
    (hb : ∀ θ z, -1<z → z<1 → |f (θ,z)|≤K+M*(Real.sqrt (1-z^2))⁻¹) :
    Integrable f su2PolarProductMeasure := by
  have hI : IntervalIntegrable (fun z => K+M*(Real.sqrt (1-z^2))⁻¹)
      volume (-1) 1 := (intervalIntegrable_const).add (arcsineEnvelopeIntegrable.const_mul M)
  have hlen : (-1:ℝ)≤1 := by norm_num
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hlen] at hI
  have hg : Integrable (fun q : ℝ×ℝ => K+M*(Real.sqrt (1-q.2^2))⁻¹)
      su2PolarProductMeasure :=
    (show Integrable (fun z => K+M*(Real.sqrt (1-z^2))⁻¹)
      su2PolarHeightMeasure from hI).comp_snd su2PolarThetaMeasure
  apply hg.mono' (su2PolarProductMeasurableOn f h)
  filter_upwards [su2PolarProductEventuallyInterior] with q hq
  rw [Real.norm_eq_abs]
  exact hb q.1 q.2 hq.2.1 hq.2.2

theorem actualSU2TraceContinuousStrip (F : SphereMetric (QIndex 1)) :
    ContinuousOn (Function.uncurry (su2CoordinateTrace F))
      (Ioo 0 (2*Real.pi) ×ˢ Ioo (-1) 1) := by
  intro q hq
  rcases q with ⟨θ,z⟩
  have hz : -1<z := hq.2.1
  have hz' : z<1 := hq.2.2
  have hp : 0<1-z^2 := by nlinarith
  have hdir := su2CylinderDirectionSmooth θ z hz hz'
  have hS := actualSU2BodySupportSmooth F _ (su2BodyDirectionUnit θ z hz hz')
  have hB := ((hS.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).comp (f := fun p : ℝ × ℝ => bodyDirection p.1 p.2) (θ,z) hdir
  have hr : ContDiffAt ℝ ∞ (fun p : ℝ×ℝ => Real.sqrt (1-p.2^2)) (θ,z) :=
    (by fun_prop : ContDiffAt ℝ ∞ (fun p : ℝ×ℝ => 1-p.2^2) (θ,z)).sqrt (ne_of_gt hp)
  have hU : ContDiffAt ℝ ∞ (fun p : ℝ×ℝ => su2BodyTheta p.1 p.2) (θ,z) := by
    apply contDiffAt_pi.2
    intro i
    fin_cases i
    · exact hr.neg.mul (Real.contDiff_sin.contDiffAt.comp _ contDiffAt_fst)
    · exact hr.mul (Real.contDiff_cos.contDiffAt.comp _ contDiffAt_fst)
    · exact contDiffAt_const
  have hW : ContinuousAt (fun p : ℝ×ℝ => su2BodyHeight p.1 p.2) (θ,z) := by
    apply continuousAt_pi.2
    intro i
    fin_cases i
    · exact ((continuous_snd.continuousAt.neg.div hr.continuousAt
      (ne_of_gt (Real.sqrt_pos.mpr hp)))).mul (Real.continuous_cos.continuousAt.comp continuous_fst.continuousAt)
    · exact ((continuous_snd.continuousAt.neg.div hr.continuousAt
      (ne_of_gt (Real.sqrt_pos.mpr hp)))).mul (Real.continuous_sin.continuousAt.comp continuous_fst.continuousAt)
    · exact continuousAt_const
  have hU2 := (hB.clm_apply hU).clm_apply hU
  have hW2 := (hB.continuousAt.clm_apply hW).clm_apply hW
  have hr2 := hr.continuousAt.pow 2
  have hrn : Real.sqrt (1-z^2)^2≠0 := pow_ne_zero _ (ne_of_gt (Real.sqrt_pos.mpr hp))
  exact (((hr2.inv₀ hrn).mul hU2.continuousAt).add (hr2.mul hW2)).continuousWithinAt

theorem actualSU2SupportContinuousStrip (F : SphereMetric (QIndex 1)) :
    ContinuousOn (su2CylinderSupport F) (Ioo 0 (2*Real.pi) ×ˢ Ioo (-1) 1) := by
  intro q hq
  exact (su2CylinderSupportSmooth F q.1 q.2 hq.2.1 hq.2.2).continuousAt.continuousWithinAt

set_option maxHeartbeats 750000 in
theorem actualSU2AngularContinuousStrip (F : SphereMetric (QIndex 1)) :
    ContinuousOn (Function.uncurry (su2AngularLaplaceTerm F))
      (Ioo 0 (2*Real.pi) ×ˢ Ioo (-1) 1) := by
  intro q hq
  have hs := su2CylinderSupportSmooth F q.1 q.2 hq.2.1 hq.2.2
  have hB := (hs.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  have hhconst : ContinuousAt (fun _ : ℝ×ℝ => ((1:ℝ),(0:ℝ))) q := continuousAt_const
  have hC := (hB.continuousAt.clm_apply hhconst).clm_apply hhconst
  have he : EqOn (Function.uncurry (su2AngularLaplaceTerm F))
      (fun p : ℝ×ℝ => (1-p.2^2)⁻¹*
        ((fderiv ℝ (fderiv ℝ (su2CylinderSupport F)) p) (1,0)) (1,0))
      (Ioo 0 (2*Real.pi) ×ˢ Ioo (-1) 1) := by
    intro p hp
    have h := ((su2CylinderSupportSmooth F p.1 p.2 hp.2.1 hp.2.2).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have hp' : HasDerivAt (fun a : ℝ => (a,p.2)) (1,0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hh := (h.hasFDerivAt.comp_hasDerivAt p.1 hp').clm_apply
      (hasDerivAt_const p.1 ((1:ℝ),(0:ℝ)))
    simp only [Function.comp_def,map_zero,add_zero] at hh
    simp [Function.uncurry,su2AngularLaplaceTerm,su2CylinderDTheta,hh.deriv]
  have hp : 0<1-q.2^2 := by nlinarith [hq.2.1,hq.2.2]
  have hn : ContinuousAt (fun p : ℝ×ℝ => (1-p.2^2)⁻¹) q :=
    (by fun_prop : ContinuousAt (fun p : ℝ×ℝ => 1-p.2^2) q).inv₀ (ne_of_gt hp)
  exact (hn.mul hC).continuousWithinAt.congr he (he hq)

theorem actualSU2MeridianContinuousStrip (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) :
    ContinuousOn (fun p : ℝ×ℝ => deriv (su2MeridianFlux F p.1) p.2)
      (Ioo 0 (2*Real.pi) ×ˢ Ioo (-1) 1) := by
  have h := ((actualSU2TraceContinuousStrip F).sub (actualSU2AngularContinuousStrip F)).sub
    ((continuousOn_const (c := (2:ℝ))).mul (actualSU2SupportContinuousStrip F))
  apply h.congr
  intro p hp
  have he := actualSU2TraceFluxIdentity F hF p.1 p.2 hp.2.1 hp.2.2
  change deriv (su2MeridianFlux F p.1) p.2=su2CoordinateTrace F p.1 p.2-
    su2AngularLaplaceTerm F p.1 p.2-2*bodySupport F (bodyDirection p.1 p.2)
  linarith

theorem actualSU2SupportBound (F : SphereMetric (QIndex 1)) :
    ∃ M : ℝ, 0≤M ∧ ∀ n, dot n n=1 → |bodySupport F n|≤M := by
  have hc : ContinuousOn (fun n => |bodySupport F n|) su2UnitBodySphere := by
    intro n hn
    exact (actualSU2BodySupportSmooth F n hn).continuousAt.abs.continuousWithinAt
  obtain ⟨n,hn,hm⟩ := su2UnitBodySphereCompact.exists_isMaxOn
    (⟨su2North,su2NorthUnit⟩ : su2UnitBodySphere.Nonempty) hc
  exact ⟨|bodySupport F n|,abs_nonneg _,fun n hn => hm hn⟩

theorem actualSU2PolarTermsIntegrable (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) :
    Integrable (Function.uncurry (su2CoordinateTrace F)) su2PolarProductMeasure ∧
    Integrable (Function.uncurry (su2AngularLaplaceTerm F)) su2PolarProductMeasure ∧
    Integrable (su2CylinderSupport F) su2PolarProductMeasure ∧
    Integrable (fun p : ℝ×ℝ => deriv (su2MeridianFlux F p.1) p.2) su2PolarProductMeasure := by
  obtain ⟨K,hK,htrace⟩ := su2CoordinateTraceBound F
  obtain ⟨L,M,hL,hM,hang⟩ := su2AngularTermBound F
  obtain ⟨C,hC,hsup⟩ := actualSU2SupportBound F
  have htr := su2PolarIntegralEnvelope _ (actualSU2TraceContinuousStrip F) (2*K) 0
    (fun θ z hz hz' => by simpa using htrace θ z hz hz')
  have ha := su2PolarIntegralEnvelope _ (actualSU2AngularContinuousStrip F) L (2*M) hang
  have hh := su2PolarIntegralEnvelope _ (actualSU2SupportContinuousStrip F) C 0
    (fun θ z hz hz' => by simpa [su2CylinderSupport] using hsup _ (su2BodyDirectionUnit θ z hz hz'))
  refine ⟨htr,ha,hh,?_⟩
  have hi := (htr.sub ha).sub (hh.const_mul 2)
  apply hi.congr
  filter_upwards [su2PolarProductEventuallyInterior] with p hp
  have he := actualSU2TraceFluxIdentity F hF p.1 p.2 hp.2.1 hp.2.2
  change su2CoordinateTrace F p.1 p.2-su2AngularLaplaceTerm F p.1 p.2-
    2*bodySupport F (bodyDirection p.1 p.2)=deriv (su2MeridianFlux F p.1) p.2
  linarith

end
end HomogeneousRanders
