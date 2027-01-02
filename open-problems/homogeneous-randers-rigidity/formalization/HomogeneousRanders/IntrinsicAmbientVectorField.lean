import HomogeneousRanders.ActualAmbientSpray

/-! A single actual ambient vector field on the F-unit tangent
locus, with a smooth extension near each of its points. It is
independent of the arbitrary choice of covering chart. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

theorem actualAmbientSprayExtensionsAgree {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C D : SphereChart ι n) (z : Vec ι × Vec ι)
    (hz : z∈finslerUnitTangentLocus F)
    (hc : z.1∈C.X '' C.U) (hd : z.1∈D.X '' D.U) :
    chartAmbientSprayExtension F C z=chartAmbientSprayExtension F D z := by
  let q := C.Y z.1
  let v := fderiv ℝ C.Y z.1 z.2
  let a := sphereChartTransition C D
  have hq : q∈C.U := chartInverseInDomain C _ hc
  have hbase : C.X q=z.1 := C.rightInverse _ hc
  have htan : Tangent (C.X q) z.2 := by rw [hbase]; exact hz.2.1
  have hlift : fderiv ℝ C.X q v=z.2 := by
    change fderiv ℝ C.X q (fderiv ℝ C.Y z.1 z.2)=z.2
    rw [←hbase]
    exact chartDifferentialInverseOnTangent C q z.2 hq htan
  have hv : v≠0 := by
    intro h
    rw [h,map_zero] at hlift
    have hu := hz.2.2
    rw [←hlift,F.zero _ hz.1] at hu
    norm_num at hu
  have ht : C.X q∈D.X '' D.U := by rwa [hbase]
  have hA := chartAmbientAccelerationOverlap F C D q v hq hv ht
  change chartAmbientAcceleration F C q v=
    chartAmbientAcceleration F D (a q) (fderiv ℝ a q v) at hA
  have ha : a q=D.Y z.1 := by unfold a sphereChartTransition; rw [hbase]
  have hDq : a q∈D.U := chartInverseInDomain D _ ht
  have hDbase : D.X (a q)=z.1 := (D.rightInverse _ ht).trans hbase
  have htr := actualChartTransitionTangentLift C D q v hq ht
  change fderiv ℝ D.X (a q) (fderiv ℝ a q v)=fderiv ℝ C.X q v at htr
  rw [hlift] at htr
  have hvel := congrArg (fderiv ℝ D.Y (D.X (a q))) htr
  rw [chartDifferentialLeftInverse D (a q) _ hDq,hDbase] at hvel
  apply Prod.ext
  · rfl
  · change chartAmbientAcceleration F C q v=
      chartAmbientAcceleration F D (D.Y z.1) (fderiv ℝ D.Y z.1 z.2)
    rwa [ha,hvel] at hA

open scoped Classical in
def intrinsicAmbientField {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n)
    (z : Vec ι × Vec ι) : Vec ι × Vec ι :=
  if hz : z∈finslerUnitTangentLocus F then
    chartAmbientSprayExtension F (Classical.choose (hAtlas z.1 hz.1)) z
  else 0

theorem intrinsicAmbientFieldOnChart {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n) (C : SphereChart ι n)
    (z : Vec ι × Vec ι) (hz : z∈finslerUnitTangentLocus F)
    (ht : z.1∈C.X '' C.U) :
    intrinsicAmbientField F hAtlas z=chartAmbientSprayExtension F C z := by
  unfold intrinsicAmbientField
  rw [dif_pos hz]
  obtain ⟨q,hq,hbase⟩ := Classical.choose_spec (hAtlas z.1 hz.1)
  exact actualAmbientSprayExtensionsAgree F _ C z hz ⟨q,hq,hbase⟩ ht

theorem intrinsicAmbientFieldLocalExtension {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n)
    (z : Vec ι × Vec ι) (hz : z∈finslerUnitTangentLocus F) :
    ∃ A : (Vec ι × Vec ι) → Vec ι × Vec ι, ContDiffAt ℝ ∞ A z ∧
      ∀ᶠ w in nhds z, w∈finslerUnitTangentLocus F →
        intrinsicAmbientField F hAtlas w=A w := by
  obtain ⟨C,q,hq,hx⟩ := hAtlas z.1 hz.1
  have hc : z.1∈C.X '' C.U := ⟨q,hq,hx⟩
  refine ⟨chartAmbientSprayExtension F C,chartAmbientSprayExtensionSmooth F C z hz hc,?_⟩
  obtain ⟨W,hW,himage⟩ := C.relativelyOpen
  have hzw : z.1∈W := by rw [himage] at hc; exact hc.1
  filter_upwards [continuous_fst.continuousAt.eventually (hW.mem_nhds hzw)] with w hw hwt
  exact intrinsicAmbientFieldOnChart F hAtlas C w hwt
    (by rw [himage]; exact ⟨hw,hwt.1⟩)

theorem intrinsicAmbientFieldContinuousOn {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n) :
    ContinuousOn (intrinsicAmbientField F hAtlas) (finslerUnitTangentLocus F) := by
  intro z hz
  obtain ⟨A,hA,he⟩ := intrinsicAmbientFieldLocalExtension F hAtlas z hz
  have he' : intrinsicAmbientField F hAtlas =ᶠ[nhdsWithin z (finslerUnitTangentLocus F)] A :=
    eventually_nhdsWithin_iff.mpr he
  have hval : intrinsicAmbientField F hAtlas z=A z :=
    (mem_of_mem_nhds he) hz
  exact hA.continuousAt.continuousWithinAt.congr_of_eventuallyEq he' hval

end
end HomogeneousRanders
