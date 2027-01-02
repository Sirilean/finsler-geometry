import HomogeneousRanders.ActualAngularJacobiVariation
import HomogeneousRanders.ActualGlobalKillingMomentum

/-! Actual angular initial variations are normal. The original
energy is constant along every actual nearby unit trajectory;
its differentiated equation and the true Euler-Lagrange
equation give constant variation momentum. Its initial value
is zero because the initial foot point is fixed. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators
open Filter Topology Set

theorem actualAngularChartFirstReadout {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (z u : Vec ι×Vec ι)
    (hz : z∈finslerUnitTangentLocus F)
    (c : ℝ→Vec ι×Vec ι) (hc0 : c 0=z) (hc : HasDerivAt c u 0)
    (hcK : ∀ᶠ s in nhds 0,c s∈finslerUnitTangentLocus F)
    (C : SphereChart ι n) (t : ℝ) (ht : (P.flow z t).1∈C.X '' C.U) :
    let V := fun r=>fderiv ℝ (actualChartPhaseRead C) (P.flow z r) (actualFamilyVariation P z u r)
    let j := fun r=>fderiv ℝ C.Y (P.flow z r).1 (actualFamilyVariation P z u r).1
    HasDerivAt j (V t).2 t := by
  let γ := fun r=>(P.flow z r).1
  let q := fun r=>C.Y (γ r)
  let V := fun r=>fderiv ℝ (actualChartPhaseRead C) (P.flow z r) (actualFamilyVariation P z u r)
  let j := fun r=>fderiv ℝ C.Y (P.flow z r).1 (actualFamilyVariation P z u r).1
  have hγ := (P.geodesic z hz).1
  have hq := geodesicChartVelocity F C γ hγ t ht
  obtain ⟨U,hU,himage⟩ := C.relativelyOpen
  have hUt : γ t∈U := by rw [himage] at ht;exact ht.1
  have hnear : ∀ᶠ r in nhds t, γ r∈C.X '' C.U := by
    filter_upwards [hγ.1.continuous.continuousAt.eventually (hU.mem_nhds hUt)] with r hr
    rw [himage];exact ⟨hr,(hγ.2.1 r).1⟩
  have he : (fun r=>(V r).1)=ᶠ[nhds t] j := by
    filter_upwards [hnear] with r hr
    exact actualChartPhaseReadFirstDerivative C _ _ hr
  have hφ : actualChartPhaseRead C (P.flow z t)=(q t,deriv q t) := by
    apply Prod.ext
    · rfl
    · have hh := ((C.smoothY.contDiffAt (C.YdomainOpen.mem_nhds (C.imageInYdomain ht))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt t ((hγ.1.differentiable (by simp) t).hasDerivAt)
      rw [(P.geodesic z hz).2 t] at hh
      exact hh.deriv.symm
  have hV := actualFamilyChartPhaseVariation P z u hz c hc0 hc hcK C t ht
  change HasDerivAt V (fderiv ℝ (actualChartPhaseField (chartEnergy F C)) (actualChartPhaseRead C (P.flow z t)) (V t)) t at hV
  rw [hφ,show V t=((V t).1,(V t).2) from (Prod.eta _).symm,
    actualChartPhaseFieldDerivative (chartEnergy F C) _ _ _ _
      ((actualCanonicalSpraySmooth F C _ _ hq.1 hq.2.2.2).differentiableAt (by simp))] at hV
  have h := (ContinuousLinearMap.fst ℝ (Vec (Fin n)) (Vec (Fin n))).hasFDerivAt.comp_hasDerivAt t hV
  exact h.congr_of_eventuallyEq he.symm

theorem actualFamilyChartEnergyVariationZero {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (z u : Vec ι×Vec ι)
    (hz : z∈finslerUnitTangentLocus F)
    (c : ℝ→Vec ι×Vec ι) (hc0 : c 0=z) (hc : HasDerivAt c u 0)
    (hcK : ∀ᶠ s in nhds 0,c s∈finslerUnitTangentLocus F)
    (C : SphereChart ι n) (t : ℝ) (ht : (P.flow z t).1∈C.X '' C.U) :
    let γ := fun r=>(P.flow z r).1
    let q := fun r=>C.Y (γ r)
    let j := fun r=>fderiv ℝ C.Y (γ r) (actualFamilyVariation P z u r).1
    let L := chartEnergy F C
    (∑ i,dX L (q t) (deriv q t) i*j t i)+
      (∑ i,dY L (q t) (deriv q t) i*deriv j t i)=0 := by
  let γ := fun r=>(P.flow z r).1
  let q := fun r=>C.Y (γ r)
  let j := fun r=>fderiv ℝ C.Y (γ r) (actualFamilyVariation P z u r).1
  let L := chartEnergy F C
  let d := fun s=>actualChartPhaseRead C (P.flow (c s) t)
  let V := fderiv ℝ (actualChartPhaseRead C) (P.flow z t) (actualFamilyVariation P z u t)
  have hγ := (P.geodesic z hz).1
  have hq := geodesicChartVelocity F C γ hγ t ht
  have hφ : actualChartPhaseRead C (P.flow z t)=(q t,deriv q t) := by
    apply Prod.ext
    · rfl
    · have hh := ((C.smoothY.contDiffAt (C.YdomainOpen.mem_nhds (C.imageInYdomain ht))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt t ((hγ.1.differentiable (by simp) t).hasDerivAt)
      rw [(P.geodesic z hz).2 t] at hh
      exact hh.deriv.symm
  have hd0 : d 0=(q t,deriv q t) := by rw [show d 0=actualChartPhaseRead C (P.flow z t) from by simp [d,hc0],hφ]
  have hd := (actualChartPhaseReadSmooth C (P.flow z t) ht).differentiableAt (by simp)
  have hflow := actualFamilyVariationFromCurve P z u c hc0 hc t
  have hd' : HasDerivAt d V 0 := by
    rw [←show P.flow (c 0) t=P.flow z t from by rw [hc0]] at hd
    simpa [V,d,hc0] using hd.hasFDerivAt.comp_hasDerivAt 0 hflow
  have hV1 : V.1=j t := actualChartPhaseReadFirstDerivative C _ _ ht
  have hV2 : V.2=deriv j t :=
    (actualAngularChartFirstReadout P z u hz c hc0 hc hcK C t ht).deriv.symm
  have hd1 := (ContinuousLinearMap.fst ℝ (Vec (Fin n)) (Vec (Fin n))).hasFDerivAt.comp_hasDerivAt 0 hd'
  have hd2 := (ContinuousLinearMap.snd ℝ (Vec (Fin n)) (Vec (Fin n))).hasFDerivAt.comp_hasDerivAt 0 hd'
  change HasDerivAt (fun s => (d s).1) V.1 0 at hd1
  change HasDerivAt (fun s => (d s).2) V.2 0 at hd2
  rw [hV1] at hd1
  rw [hV2] at hd2
  obtain ⟨U,hU,himage⟩ := C.relativelyOpen
  have hUt : γ t∈U := by rw [himage] at ht;exact ht.1
  have hcU : ∀ᶠ s in nhds 0,(P.flow (c s) t).1∈U := by
    have h := continuous_fst.continuousAt.comp hflow.continuousAt
    have h0' : (P.flow (c 0) t).1=γ t := by rw [hc0]
    exact h.eventually (hU.mem_nhds (show (P.flow (c 0) t).1∈U from h0'.symm ▸ hUt))
  have hInvHalf : (fun s => L (d s).1 (d s).2)=ᶠ[nhds 0] (fun _=>(1:ℝ)/2) := by
    filter_upwards [hcK,hcU] with s hs hsU
    let w := P.flow (c s) t
    have hw := P.unitInvariant (c s) hs t
    have hchart : w.1∈C.X '' C.U := by rw [himage];exact ⟨hsU,hw.1⟩
    have hbase := C.rightInverse _ hchart
    have htan : Tangent (C.X (C.Y w.1)) w.2 := by rw [hbase];exact hw.2.1
    have hvel := chartDifferentialInverseOnTangent C _ w.2 (chartInverseInDomain C _ hchart) htan
    change energy F.F (C.X (C.Y w.1)) (fderiv ℝ C.X (C.Y w.1) (fderiv ℝ C.Y w.1 w.2))=_
    rw [hbase] at hvel;rw [hvel,hbase]
    unfold energy
    rw [hw.2.2]
    norm_num
  have hL0 : L (q t) (deriv q t)=1/2 := by
    have h := mem_of_mem_nhds hInvHalf
    change L (d 0).1 (d 0).2=1/2 at h
    simpa [hd0] using h
  have hInv : (fun s=>L (d s).1 (d s).2)=ᶠ[nhds 0] (fun _=>L (q t) (deriv q t)) := by
    rwa [hL0]
  exact actualLocalEnergyInvariantDerivative L (fun s=>(d s).1) (fun s=>(d s).2)
    (q t) (deriv q t) (j t) (deriv j t)
    (congrArg Prod.fst hd0) (congrArg Prod.snd hd0) hd1 hd2
    ((actualChartEnergyJointSmooth F C _ _ hq.1 hq.2.2.2).differentiableAt (by simp)) hInv

end
end HomogeneousRanders
