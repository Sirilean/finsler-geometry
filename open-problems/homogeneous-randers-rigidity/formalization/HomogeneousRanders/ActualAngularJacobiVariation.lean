import HomogeneousRanders.ActualMixedHamiltonMomentum
import HomogeneousRanders.ActualUnitFlowFamilyPack

/-! The first variation of the actual F-unit initial curve
satisfies the real linearized chart spray. The initial position
variation is zero and initial velocity variation is the given
angular tangent. The construction uses the same complete
unit geodesic family in every chart. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set

theorem actualFamilyChartPhaseVariation {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas)
    (z u : Vec ι×Vec ι) (hz : z∈finslerUnitTangentLocus F)
    (c : ℝ→Vec ι×Vec ι) (hc0 : c 0=z) (hc : HasDerivAt c u 0)
    (hcK : ∀ᶠ s in nhds 0,c s∈finslerUnitTangentLocus F)
    (C : SphereChart ι n) (t : ℝ) (ht : (P.flow z t).1∈C.X '' C.U) :
    let Z := P.flow z
    let W := actualFamilyVariation P z u
    let V := fun r=>fderiv ℝ (actualChartPhaseRead C) (Z r) (W r)
    HasDerivAt V (fderiv ℝ (actualChartPhaseField (chartEnergy F C))
      (actualChartPhaseRead C (Z t)) (V t)) t := by
  let Z := P.flow z
  let W := actualFamilyVariation P z u
  let ψ := actualChartPhaseRead C
  let B := actualChartPhaseField (chartEnergy F C)
  let d := fun s=>P.flow (c s) t
  have hd0 : d 0=Z t := by simp [d,Z,hc0]
  have hd := actualFamilyVariationFromCurve P z u c hc0 hc t
  have hunit := P.unitInvariant z hz t
  let q := C.Y (Z t).1
  let v := fderiv ℝ C.Y (Z t).1 (Z t).2
  have hq : q∈C.U := chartInverseInDomain C _ ht
  have hv : v≠0 := by
    intro h
    have hx := C.rightInverse _ ht
    have htan : Tangent (C.X q) (Z t).2 := by rw [hx];exact hunit.2.1
    have hp := chartDifferentialInverseOnTangent C q (Z t).2 hq htan
    rw [hx,←show v=fderiv ℝ C.Y (Z t).1 (Z t).2 from rfl,h,map_zero] at hp
    have hu := hunit.2.2
    rw [←hp,F.zero _ hunit.1] at hu
    norm_num at hu
  obtain ⟨U,hU,himage⟩ := C.relativelyOpen
  have htU : (Z t).1∈U := by rw [himage] at ht;exact ht.1
  have hdU : ∀ᶠ s in nhds 0,(d s).1∈U := by
    have hdc : ContinuousAt d 0 := hd.continuousAt
    exact hdc.fst.eventually (hU.mem_nhds (by change (d 0).1∈U;rw [hd0];exact htU))
  have he : (fun s=>fderiv ℝ ψ (d s) (P.A (d s)))=ᶠ[nhds 0]
    (fun s=>B (ψ (d s))) := by
    filter_upwards [hcK,hdU] with s hs hs'
    have hK : d s∈finslerUnitTangentLocus F := P.unitInvariant (c s) hs t
    have hh : (d s).1∈C.X '' C.U := by rw [himage];exact ⟨hs',hK.1⟩
    rw [←P.registerA hK]
    exact actualChartPhasePushforward F hAtlas C (d s) hK hh
  exact actualDirectionalVariationTransform P.A B ψ Z W d t
    (P.solution z t) (P.variation z u t) hd0 hd
    (P.smoothA.differentiable (by simp) _)
    (actualChartPhaseFieldDifferentiable F C q v hq hv)
    (actualChartPhaseReadSmooth C (Z t) ht) he

theorem actualFamilyVariationTangent {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas)
    (z u : Vec ι×Vec ι) (hz : z∈finslerUnitTangentLocus F)
    (c : ℝ→Vec ι×Vec ι) (hc0 : c 0=z) (hc : HasDerivAt c u 0)
    (hcK : ∀ᶠ s in nhds 0,c s∈finslerUnitTangentLocus F) (t : ℝ) :
    Tangent (P.flow z t).1 (actualFamilyVariation P z u t).1 := by
  let d := fun s => (P.flow (c s) t).1
  have hd0 : d 0=(P.flow z t).1 := by simp [d,hc0]
  have hd := (ContinuousLinearMap.fst ℝ (Vec ι) (Vec ι)).hasFDerivAt.comp_hasDerivAt 0
    (actualFamilyVariationFromCurve P z u c hc0 hc t)
  have hh := dotCurveDerivativeActual d d 0 _ _ hd hd
  have he : (fun s => dot (d s) (d s))=ᶠ[nhds 0] (fun _=>(1:ℝ)) := by
    filter_upwards [hcK] with s hs
    by_cases h : s=0
    · rw [h,hd0];exact (P.unitInvariant z hz t).1
    exact (P.unitInvariant (c s) hs t).1
  have hzero := (hh.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const (0:ℝ) (1:ℝ))
  change dot (P.flow z t).1 (actualFamilyVariation P z u t).1=0
  rw [hd0,dotComm] at hzero
  change dot (P.flow z t).1 (actualFamilyVariation P z u t).1 + dot (P.flow z t).1 (actualFamilyVariation P z u t).1 = 0 at hzero
  linarith

theorem actualAngularVariationChartJacobi {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (z u : Vec ι×Vec ι)
    (hz : z∈finslerUnitTangentLocus F)
    (c : ℝ→Vec ι×Vec ι) (hc0 : c 0=z) (hc : HasDerivAt c u 0)
    (hcK : ∀ᶠ s in nhds 0,c s∈finslerUnitTangentLocus F)
    (C : SphereChart ι n) (t : ℝ) (ht : (P.flow z t).1∈C.X '' C.U) :
    let γ := fun r=>(P.flow z r).1
    let J := fun r=>(actualFamilyVariation P z u r).1
    let q := fun r=>C.Y (γ r)
    let j := fun r=>fderiv ℝ C.Y (γ r) (J r)
    let L := chartEnergy F C
    deriv (deriv j) t=
      (-2:ℝ) • (fderiv ℝ (fun p=>spray L p (deriv q t)) (q t) (j t)+
        fderiv ℝ (spray L (q t)) (deriv q t) (deriv j t)) := by
  let γ := fun r=>(P.flow z r).1
  let J := fun r=>(actualFamilyVariation P z u r).1
  let q := fun r=>C.Y (γ r)
  let j := fun r=>fderiv ℝ C.Y (γ r) (J r)
  let V := fun r=>fderiv ℝ (actualChartPhaseRead C) (P.flow z r) (actualFamilyVariation P z u r)
  let L := chartEnergy F C
  have hγ := (P.geodesic z hz).1
  have hq := geodesicChartVelocity F C γ hγ t ht
  obtain ⟨U,hU,himage⟩ := C.relativelyOpen
  have hUt : γ t∈U := by rw [himage] at ht;exact ht.1
  have hnear : ∀ᶠ r in nhds t, γ r∈C.X '' C.U := by
    filter_upwards [hγ.1.continuous.continuousAt.eventually (hU.mem_nhds hUt)] with r hr
    rw [himage]
    exact ⟨hr,(hγ.2.1 r).1⟩
  have hVfirst : (fun r=>(V r).1)=ᶠ[nhds t] j := by
    filter_upwards [hnear] with r hr
    exact actualChartPhaseReadFirstDerivative C _ _ hr
  have hVder : ∀ r, γ r∈C.X '' C.U →
      HasDerivAt V (fderiv ℝ (actualChartPhaseField L) (q r,deriv q r) (V r)) r := by
    intro r hr
    have h := actualFamilyChartPhaseVariation P z u hz c hc0 hc hcK C r hr
    have hφ : actualChartPhaseRead C (P.flow z r)=(q r,deriv q r) := by
      apply Prod.ext
      · rfl
      · have hh := ((C.smoothY.contDiffAt (C.YdomainOpen.mem_nhds (C.imageInYdomain hr))).differentiableAt
          (by simp)).hasFDerivAt.comp_hasDerivAt r ((hγ.1.differentiable (by simp) r).hasDerivAt)
        rw [(P.geodesic z hz).2 r] at hh
        exact hh.deriv.symm
    change HasDerivAt V (fderiv ℝ (actualChartPhaseField L) (actualChartPhaseRead C (P.flow z r)) (V r)) r at h
    rw [hφ] at h
    exact h
  have hFirstDeriv : (fun r=>deriv j r)=ᶠ[nhds t] (fun r=>(V r).2) := by
    filter_upwards [hnear,hVfirst.eventuallyEq_nhds] with r hr he
    have hrq := geodesicChartVelocity F C γ hγ r hr
    have hB := actualChartPhaseFieldDerivative L (q r) (deriv q r) (V r).1 (V r).2
      ((actualCanonicalSpraySmooth F C _ _ hrq.1 hrq.2.2.2).differentiableAt (by simp))
    have h := hVder r hr
    rw [show V r=((V r).1,(V r).2) from (Prod.eta _).symm,hB] at h
    have hfirst := (ContinuousLinearMap.fst ℝ (Vec (Fin n)) (Vec (Fin n))).hasFDerivAt.comp_hasDerivAt r h
    exact (hfirst.congr_of_eventuallyEq he.symm).deriv
  have hB := actualChartPhaseFieldDerivative L (q t) (deriv q t) (V t).1 (V t).2
    ((actualCanonicalSpraySmooth F C _ _ hq.1 hq.2.2.2).differentiableAt (by simp))
  have h := hVder t ht
  rw [show V t=((V t).1,(V t).2) from (Prod.eta _).symm,hB] at h
  have hsecond := (ContinuousLinearMap.snd ℝ (Vec (Fin n)) (Vec (Fin n))).hasFDerivAt.comp_hasDerivAt t h
  have hh := (hsecond.congr_of_eventuallyEq hFirstDeriv).deriv
  rw [hVfirst.eq_of_nhds,←hFirstDeriv.eq_of_nhds] at hh
  exact hh

end
end HomogeneousRanders
