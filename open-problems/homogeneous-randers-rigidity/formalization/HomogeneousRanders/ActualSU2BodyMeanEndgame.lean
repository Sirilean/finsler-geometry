import HomogeneousRanders.ActualSU2GlobalAreaConnector

/-! Final actual mean calculation with an explicitly stated
rotated-coordinate measure registration (proved independently
by the area-chart construction). The same global area and
same actual flow give both weighted angular-increment identities.
Their ratio is the original mean, including the finite-order case. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped Interval ContDiff
open Filter Topology Set MeasureTheory

def su2FrameSphereRotation (e f n : Vec (Fin 3))
    (he : dot e e=1) (hf : dot f f=1) (hn : dot n n=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0) (u : SU2BodySphere) : SU2BodySphere :=
  ⟨su2FrameRotation e f n u.val,
    (su2FrameRotationPair e f n he hf hn hef hne hnf _ _).trans u.property⟩

theorem su2FrameSphereRotationMeasurable (e f n : Vec (Fin 3))
    (he : dot e e=1) (hf : dot f f=1) (hn : dot n n=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0) :
    Measurable (su2FrameSphereRotation e f n he hf hn hef hne hnf) := by
  apply Continuous.measurable
  apply Continuous.subtype_mk
  exact (su2FrameRotation e f n).toContinuousLinearMap.continuous.comp continuous_subtype_val

theorem su2RotatedHeightReadMeasurable (F : SphereMetric (QIndex 1))
    (e f n : Vec (Fin 3)) :
    Measurable (fun u : SU2BodySphere => su2RotatedHeightRead F e f n u.val) := by
  let R := (su2FrameRotation e f n).toContinuousLinearMap
  let I := (su2FrameInverse e f n).toContinuousLinearMap
  let q := fun u : SU2BodySphere => I u.val
  have hq : Continuous q := I.continuous.comp continuous_subtype_val
  have hg : Continuous (fun u : SU2BodySphere => su2BodyGrad F u.val) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    have h := actualSU2BodySupportSmooth F u.val u.property
    have hh : ContDiffAt ℝ ∞ (su2BodyGrad F) u.val :=
      (roundGradientLinear (ι:=Fin 3)).toContinuousLinearMap.contDiff.contDiffAt.comp _
        (h.fderiv_right (by simp))
    exact hh.continuousAt.comp continuous_subtype_val.continuousAt
  have hw : Measurable (fun u => R (su2RotatedHeightVector (q u))) := by
    apply R.continuous.measurable.comp
    apply measurable_pi_lambda
    intro i
    fin_cases i <;> simp [su2RotatedHeightVector] <;> fun_prop
  unfold su2RotatedHeightRead dot
  exact Finset.measurable_sum _ (fun i hi =>
    ((measurable_pi_apply i).comp hg.measurable).mul ((measurable_pi_apply i).comp hw))

theorem su2RotatedIncrementMeasurable (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (e f n : Vec (Fin 3)) :
    Measurable (su2RotatedLongitudeIncrement F hF hAtlas e f n) := by
  have h : Measurable (fun p : SU2BodySphere×ℝ => -2*su2RotatedHeightRead F e f n
      (actualSU2BodyFlow F hF hAtlas p.2 p.1).val) :=
    measurable_const.mul ((su2RotatedHeightReadMeasurable F e f n).comp
      ((su2ActualBodyFlowJointMeasurable F hF hAtlas).comp measurable_swap))
  have hm := @StronglyMeasurable.integral_prod_right' SU2BodySphere ℝ ℝ _ _ su2FlowTimeMeasure
    _ _ _ _ h.stronglyMeasurable
  have he : su2RotatedLongitudeIncrement F hF hAtlas e f n=
      (fun u => ∫ t, -2*su2RotatedHeightRead F e f n
      (actualSU2BodyFlow F hF hAtlas t u).val ∂su2FlowTimeMeasure) := by
    funext u
    exact (su2FlowTimeIntegral _).symm
  rw [he]
  exact hm.measurable

theorem actualSU2BodyMeanFromRotatedArea (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (a : Vec (QIndex 1))
    (hEnd : ∀ γ, UnitGeodesic 3 F γ → γ 0=baseX (by decide : 1≤1) →
      γ Real.pi=a ∧ ∀ t, 0<t → t≤Real.pi → γ t≠baseX (by decide : 1≤1))
    (e f n : Vec (Fin 3)) (he : dot e e=1) (hf : dot f f=1) (hn : dot n n=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0)
    (hor : su2BodyCross e f=n)
    (hcrit : su2BodySphericalGrad F n=0) (hcrit' : su2BodySphericalGrad F (-n)=0)
    (hsum : bodySupport F n+bodySupport F (-n)=2)
    (hne' : bodySupport F n≠bodySupport F (-n))
    (hrot : MeasurePreserving (su2FrameSphereRotation e f n he hf hn hef hne hnf)
      su2ActualSphereArea su2ActualSphereArea) :
    bodyAreaIntegral F=4*Real.pi := by
  let P := su2FrameSphereRotation e f n he hf hn hef hne hnf ∘ su2HamiltonCylinderBodyTotal
  let H := fun u : SU2BodySphere => bodySupport F u.val
  let G := fun u : SU2BodySphere => su2RotatedHeightRead F e f n u.val
  let D := su2RotatedLongitudeIncrement F hF hAtlas e f n
  have hP : MeasurePreserving P su2PolarProductMeasure su2ActualSphereArea :=
    hrot.comp actualSU2StandardAreaMap
  have hH := actualSU2SphereSupportMeasurable F
  have hG := su2RotatedHeightReadMeasurable F e f n
  have hD := su2RotatedIncrementMeasurable F hF hAtlas e f n
  have hP' : ∀ p (hp : p∈su2HamiltonCylinderStrip),
      P p=su2RotatedBodyPoint e f n he hf hn hef hne hnf p hp := by
    intro p hp
    apply Subtype.ext
    simp [P,su2FrameSphereRotation,su2HamiltonCylinderBodyTotal,hp,su2RotatedBodyPoint,
      su2HamiltonCylinderPoint]
  have hGeq : (fun p => G (P p))=ᵐ[su2PolarProductMeasure]
    (Function.uncurry (su2RotatedHeightPartial F e f n)) := by
    filter_upwards [su2PolarProductEventuallyInterior] with p hp
    rw [hP' p hp.2]
    unfold G su2RotatedHeightRead su2RotatedHeightPartial su2RotatedBodyPoint Function.uncurry
    rw [su2FrameInverseLeft e f n he hf hn hef hne hnf,
      su2RotatedHeightVectorCylinder p.1 p.2 hp.2.1 hp.2.2]
  have hHeq : (fun p => H (P p))=ᵐ[su2PolarProductMeasure]
    (Function.uncurry (su2RotatedSupport F e f n)) := by
    filter_upwards [su2PolarProductEventuallyInterior] with p hp
    rw [hP' p hp.2]
    rfl
  obtain ⟨hIh,hIg,hIhg⟩ := actualSU2RotatedMeanProductIntegrable F e f n he hf hn hef hne hnf
  have hGI : Integrable G su2ActualSphereArea :=
    (actualPreservingIntegrableComp _ _ _ hP G hG).mp (hIg.congr hGeq.symm)
  have hHGI : Integrable (fun u => H u*G u) su2ActualSphereArea := by
    apply (actualPreservingIntegrableComp _ _ _ hP _ (hH.mul hG)).mp
    exact hIhg.congr (hHeq.mul hGeq).symm
  have hHI : Integrable H su2ActualSphereArea :=
    (actualPreservingIntegrableComp _ _ _ hP H hH).mp (hIh.congr hHeq.symm)
  obtain ⟨δ,hδ⟩ := actualSU2CriticalAxisIncrementConstant F hF hAtlas a hEnd e f n he hf hn
    hef hne hnf hor hcrit hcrit'
  have hDeq : (fun p => D (P p))=ᵐ[su2PolarProductMeasure] (fun _ => δ) := by
    filter_upwards [su2PolarProductEventuallyInterior] with p hp
    rw [hP' p hp.2]
    exact hδ p hp.2
  have hD1 : (∫ u, D u ∂su2ActualSphereArea)=δ*(4*Real.pi) := by
    rw [←actualPreservingIntegralComp _ _ _ hP D hD,integral_congr_ae hDeq]
    have hm : (∫ _ : ℝ×ℝ, δ ∂su2PolarProductMeasure)=δ*
      (∫ _ : ℝ×ℝ, (1:ℝ) ∂su2PolarProductMeasure) := by
      rw [←integral_const_mul];simp
    rw [hm,su2PolarProductMass]
  have hD2 : (∫ u, H u*D u ∂su2ActualSphereArea)=δ*bodyAreaIntegral F := by
    erw [←actualPreservingIntegralComp _ _ _ hP _ (hH.mul hD),
      integral_congr_ae (((show (fun p => H (P p)) =ᵐ[su2PolarProductMeasure] (fun p => H (P p)) from EventuallyEq.rfl)).mul hDeq)]
    have heq : (fun p => H (P p)*δ)=(fun p => δ*H (P p)) := by funext p;ring
    erw [heq,integral_const_mul,actualPreservingIntegralComp _ _ _ hP H hH,
      actualSU2GlobalSupportArea F hF]
  have hpres := actualSU2GlobalFlowPreserving F hF hAtlas
  have hI' := hGI.const_mul (-2)
  have hA1 := actualSU2FlowAverageIntegral F hF hAtlas su2ActualSphereArea
    hpres (fun u => -2*G u) (measurable_const.mul hG) hI'
  change (∫ u, D u ∂su2ActualSphereArea)=Real.pi*(∫ u, -2*G u ∂su2ActualSphereArea) at hA1
  erw [hD1,integral_const_mul,
    ←actualPreservingIntegralComp _ _ _ hP G hG,integral_congr_ae hGeq,
    (actualSU2RotatedMeanProductEndpoint F e f n he hf hn hef hne hnf).1] at hA1
  have hI'' : Integrable (fun u => H u*(-2*G u)) su2ActualSphereArea := by
    have h := hHGI.const_mul (-2)
    convert h using 1;funext u;ring
  have hA2 := actualSU2FlowWeightedAverageIntegral F hF hAtlas su2ActualSphereArea hpres H
    (fun u => -2*G u) hH (measurable_const.mul hG) hI''
    (actualSU2BodyFlowSupportInvariant F hF hAtlas)
  change (∫ u, H u*D u ∂su2ActualSphereArea)=
    Real.pi*(∫ u, H u*(-2*G u) ∂su2ActualSphereArea) at hA2
  have hscale : (fun u => H u*(-2*G u))=(fun u => -2*(H u*G u)) := by funext u;ring
  erw [hD2,hscale,integral_const_mul,
    ←actualPreservingIntegralComp _ _ _ hP _ (hH.mul hG),
    integral_congr_ae (hHeq.mul hGeq),
    (actualSU2RotatedMeanProductEndpoint F e f n he hf hn hef hne hnf).2] at hA2
  let u := bodySupport F n
  let v := bodySupport F (-n)
  have hA1' : δ*(4*Real.pi)=(-4*Real.pi^2)*(u-v) := by
    convert hA1 using 1; unfold u v; ring
  have hA2' : δ*bodyAreaIntegral F=(-2*Real.pi^2)*(u^2-v^2) := by
    convert hA2 using 1; unfold u v; ring
  have hδne : δ≠0 := by
    intro h
    rw [h,zero_mul] at hA1'
    have hz := (mul_eq_zero.mp hA1'.symm).resolve_left
      (mul_ne_zero (by norm_num) (pow_ne_zero _ (ne_of_gt Real.pi_pos)))
    exact hne' (sub_eq_zero.mp hz)
  have hdiff : u^2-v^2=2*(u-v) := by
    change u+v=2 at hsum
    calc
      _ = (u-v)*(u+v) := by ring
      _ = _ := by rw [hsum]; ring
  have hδ : δ*bodyAreaIntegral F=δ*(4*Real.pi) := by
    rw [hA2',hdiff,hA1']
    ring
  exact mul_left_cancel₀ hδne hδ

end
end HomogeneousRanders
