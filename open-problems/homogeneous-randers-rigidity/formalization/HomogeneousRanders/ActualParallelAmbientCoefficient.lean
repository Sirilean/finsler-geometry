import HomogeneousRanders.ActualAmbientSpray
import HomogeneousRanders.ActualIndexPicone

/-! Genuine ambient coefficient of canonical parallel transport.
Take half the vertical derivative of the actual ambient
acceleration, restricting the direction to the tangent plane.
The coefficient is intrinsically independent of the chart
by differentiating the already proved ambient acceleration
overlap along actual tangent velocity perturbations. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped ContDiff

def chartAmbientVelocityAcceleration {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (x : Vec ι) (y : Vec ι) : Vec ι :=
  chartAmbientAcceleration F C (C.Y x) (fderiv ℝ C.Y x y)

def chartParallelAmbientCoefficient {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (x y u : Vec ι) : Vec ι :=
  (1/2:ℝ) • (fderiv ℝ (chartAmbientVelocityAcceleration F C x) y) (tangentProjection x u)

theorem chartAmbientVelocityAccelerationOverlap {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C D : SphereChart ι n) (x y : Vec ι)
    (hx : OnSphere x) (hy : Tangent x y) (hyn : y≠0)
    (hC : x∈C.X '' C.U) (hD : x∈D.X '' D.U) :
    chartAmbientVelocityAcceleration F C x y=chartAmbientVelocityAcceleration F D x y := by
  have hxy : OnSphere x ∧ Tangent x y := ⟨hx,hy⟩
  let q := C.Y x
  let r := D.Y x
  let v := fderiv ℝ C.Y x y
  let w := fderiv ℝ D.Y x y
  have hq := chartInverseInDomain C x hC
  have hr := chartInverseInDomain D x hD
  have hCX : C.X q=x := C.rightInverse _ hC
  have hDX : D.X r=x := D.rightInverse _ hD
  have hv : fderiv ℝ C.X q v=y := by
    unfold v
    rw [←hCX]
    exact chartDifferentialInverseOnTangent C q y hq (hCX ▸ hxy.2)
  have hw : fderiv ℝ D.X r w=y := by
    unfold w
    rw [←hDX]
    exact chartDifferentialInverseOnTangent D r y hr (hDX ▸ hxy.2)
  have hvN : v≠0 := by intro h;rw [h,map_zero] at hv;exact hyn hv.symm
  have hqD : C.X q∈D.X '' D.U := hCX.symm ▸ hD
  have hT := actualChartTransitionTangentLift C D q v hq hqD
  have ha : sphereChartTransition C D q=r := by unfold sphereChartTransition r;rw [hCX]
  change fderiv ℝ D.X (sphereChartTransition C D q) (fderiv ℝ (sphereChartTransition C D) q v)=_ at hT
  rw [ha,hv] at hT
  have hTv : fderiv ℝ (sphereChartTransition C D) q v=w :=
    chartTangentInjective D r hr (hT.trans hw.symm)
  have hh := chartAmbientAccelerationOverlap F C D q v hq hvN hqD
  dsimp only at hh
  rwa [ha,hTv] at hh

theorem chartParallelAmbientCoefficientOverlap {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C D : SphereChart ι n) (x y u : Vec ι)
    (hz : (x,y)∈finslerUnitTangentLocus F)
    (hC : x∈C.X '' C.U) (hD : x∈D.X '' D.U) :
    chartParallelAmbientCoefficient F C x y u=chartParallelAmbientCoefficient F D x y u := by
  let w := tangentProjection x u
  let l := fun t : ℝ=>y+t • w
  have hw : Tangent x w := normalProjectionNormal _ _ hz.1
  have hyn : y≠0 := by intro h;have hunit:=hz.2.2;rw [h,F.zero x hz.1] at hunit;norm_num at hunit
  have hl : HasDerivAt l w 0 := by simpa [l] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add y
  have hl0 : l 0=y := by simp [l]
  have hlne : ∀ᶠ t in nhds (0:ℝ),l t≠0 :=
    hl.continuousAt.eventually (isOpen_compl_singleton.mem_nhds (by simpa [hl0] using hyn))
  have hlt : ∀ t,Tangent x (l t) := by
    intro t
    unfold l Tangent at *
    rw [dotAddRight,dotSmulRight,show dot x y=0 from hz.2.1,hw,mul_zero,add_zero]
  have hEq : (fun t=>chartAmbientVelocityAcceleration F C x (l t))=ᶠ[nhds 0]
      (fun t=>chartAmbientVelocityAcceleration F D x (l t)) := by
    filter_upwards [hlne] with t ht
    exact chartAmbientVelocityAccelerationOverlap F C D x (l t) hz.1 (hlt t) ht hC hD
  have hsC := (chartAmbientSprayExtensionSmooth F C (x,y) hz hC).snd.comp y
    (show ContDiffAt ℝ ∞ (fun v : Vec ι=>(x,v)) y by fun_prop)
  have hsD := (chartAmbientSprayExtensionSmooth F D (x,y) hz hD).snd.comp y
    (show ContDiffAt ℝ ∞ (fun v : Vec ι=>(x,v)) y by fun_prop)
  change ContDiffAt ℝ ∞ (chartAmbientVelocityAcceleration F C x) y at hsC
  change ContDiffAt ℝ ∞ (chartAmbientVelocityAcceleration F D x) y at hsD
  have h1 := (hsC.differentiableAt (by simp)).hasFDerivAt
  have h2 := (hsD.differentiableAt (by simp)).hasFDerivAt
  rw [←hl0] at h1 h2
  have he := (h1.comp_hasDerivAt 0 hl).unique ((h2.comp_hasDerivAt 0 hl).congr_of_eventuallyEq hEq)
  rw [hl0] at he
  unfold chartParallelAmbientCoefficient
  exact congrArg (fun v : Vec ι=>(1/2:ℝ) • v) he

end
end HomogeneousRanders
