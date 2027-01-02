import HomogeneousRanders.ActualCrossChartSpray

/-! The true ambient acceleration of a coordinate geodesic,
calculated from its chart and canonical spray. Its value is
independent of the chosen overlapping chart. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

def chartAmbientAcceleration {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n)) : Vec ι :=
  ((fderiv ℝ (fderiv ℝ C.X) q) v) v+
    fderiv ℝ C.X q ((-2:ℝ) • spray (chartEnergy F C) q v)

theorem chartAmbientVelocityDerivative {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (q v : ℝ → Vec (Fin n)) (t : ℝ) (hq : q t∈C.U)
    (hqd : HasDerivAt q (v t) t)
    (hvd : HasDerivAt v ((-2:ℝ) • spray (chartEnergy F C) (q t) (v t)) t) :
    HasDerivAt (fun r => fderiv ℝ C.X (q r) (v r))
      (chartAmbientAcceleration F C (q t) (v t)) t := by
  have hX := C.smoothX.contDiffAt (C.openU.mem_nhds hq)
  have hD := (hX.fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hqd
  simpa [chartAmbientAcceleration,add_comm] using hD.clm_apply hvd

theorem chartAmbientAccelerationOverlap {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C D : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) (ht : C.X q∈D.X '' D.U) :
    let a := sphereChartTransition C D
    chartAmbientAcceleration F C q v=
      chartAmbientAcceleration F D (a q) (fderiv ℝ a q v) := by
  obtain ⟨Q,V,hQ0,hV0,ε,hε,hode⟩ := actualLocalCanonicalGeodesicSolution F C q v hq hv
  let a := sphereChartTransition C D
  let P := fun r => a (Q r)
  let W := fun r => fderiv ℝ a (Q r) (V r)
  have h0 : (0:ℝ)∈Set.Ioo (-ε) ε := ⟨by linarith,hε⟩
  obtain ⟨hQ,hV⟩ := hode 0 h0
  have hQq : Q 0∈C.U := by rwa [hQ0]
  have hVn : V 0≠0 := by rwa [hV0]
  have hQt : C.X (Q 0)∈D.X '' D.U := by rwa [hQ0]
  have hP0 : P 0∈D.U := chartInverseInDomain D _ hQt
  obtain ⟨hP,hW⟩ := actualCrossChartPreservesSpray F C D Q V 0 hQq hVn hQt hQ hV
  have hleft := chartAmbientVelocityDerivative F C Q V 0 hQq hQ hV
  have hright := chartAmbientVelocityDerivative F D P W 0 hP0 hP hW
  have he : (fun r => fderiv ℝ D.X (P r) (W r))=ᶠ[nhds 0]
      (fun r => fderiv ℝ C.X (Q r) (V r)) := by
    filter_upwards [hQ.continuousAt.tendsto.eventually
      (chartTransitionNearOverlap C D (Q 0) hQq hQt)] with r hr
    exact actualChartTransitionTangentLift C D (Q r) (V r) hr.1 hr.2
  have h := hleft.unique (hright.congr_of_eventuallyEq he.symm)
  change chartAmbientAcceleration F C (Q 0) (V 0)=
    chartAmbientAcceleration F D (a (Q 0)) (fderiv ℝ a (Q 0) (V 0)) at h
  rwa [hQ0,hV0] at h

def chartAmbientSprayExtension {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (z : Vec ι × Vec ι) : Vec ι × Vec ι :=
  (z.2,chartAmbientAcceleration F C (C.Y z.1) (fderiv ℝ C.Y z.1 z.2))

theorem chartAmbientSprayExtensionSmooth {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (z : Vec ι × Vec ι)
    (hz : z∈finslerUnitTangentLocus F) (ht : z.1∈C.X '' C.U) :
    ContDiffAt ℝ ∞ (chartAmbientSprayExtension F C) z := by
  let q := C.Y z.1
  let v := fderiv ℝ C.Y z.1 z.2
  have hq : q∈C.U := chartInverseInDomain C _ ht
  have hbase : C.X q=z.1 := C.rightInverse _ ht
  have htan : Tangent (C.X q) z.2 := by rw [hbase]; exact hz.2.1
  have hne : z.2≠0 := by
    intro h
    have hunit := hz.2.2
    rw [h,F.zero _ hz.1] at hunit
    norm_num at hunit
  have hlift : fderiv ℝ C.X q v=z.2 := by
    change fderiv ℝ C.X q (fderiv ℝ C.Y z.1 z.2)=z.2
    rw [←hbase]
    exact chartDifferentialInverseOnTangent C q z.2 hq htan
  have hv : v≠0 := by intro h; rw [h,map_zero] at hlift; exact hne hlift.symm
  have hY := C.smoothY.contDiffAt (C.YdomainOpen.mem_nhds (C.imageInYdomain ht))
  have hX := C.smoothX.contDiffAt (C.openU.mem_nhds hq)
  have hS := actualCanonicalSpraySmooth F C q v hq hv
  have hqS : ContDiffAt ℝ ∞ (fun p : Vec ι × Vec ι => C.Y p.1) z :=
    hY.comp z contDiffAt_fst
  have hvS : ContDiffAt ℝ ∞ (fun p : Vec ι × Vec ι => fderiv ℝ C.Y p.1 p.2) z :=
    ((hY.fderiv_right (by simp)).comp z contDiffAt_fst).clm_apply contDiffAt_snd
  have hX1 := hX.fderiv_right (m := ∞) (by simp)
  have hX2 := hX1.fderiv_right (m := ∞) (by simp)
  unfold chartAmbientSprayExtension chartAmbientAcceleration
  exact contDiffAt_snd.prodMk
    ((((hX2.comp z hqS).clm_apply hvS).clm_apply hvS).add
      ((hX1.comp z hqS).clm_apply ((hS.comp z (hqS.prodMk hvS)).const_smul (-2:ℝ))))

end
end HomogeneousRanders
