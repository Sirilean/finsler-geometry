import HomogeneousRanders.ActualWronskianMomentum
import HomogeneousRanders.ActualPhaseJacobi

/-! Differentiating the actual phase tangent-lift identity gives
the true infinitesimal cotangent lift. The derivative of the
phase differential is identified with the derivative of the
actual coordinate Killing generator by mixed symmetry. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

def chartPhaseGenerator {k n : ℕ} (C : SphereChart (QIndex k) n)
    (e : QVec k) (ξ : Q4) (q : Vec (Fin n)) : Vec (Fin n) :=
  deriv (fun s => chartLinePhaseAction C e ξ s q) 0

theorem chartPhaseGeneratorSmooth {k n : ℕ} (C : SphereChart (QIndex k) n)
    (e : QVec k) (ξ : Q4) (q : Vec (Fin n)) (hq : q∈C.U) :
    ContDiffAt ℝ ∞ (chartPhaseGenerator C e ξ) q := by
  let A := chartLinePhaseAction C e ξ
  have hA := chartLinePhaseJointSmoothAt C e ξ q hq
  have hD := hA.fderiv_right (m := ∞) (by simp)
  have hm : ContDiffAt ℝ ∞ (fun z : Vec (Fin n) => ((0:ℝ),z)) q := by fun_prop
  have h := (hD.comp q hm).clm_apply
    (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Vec (Fin n) => ((1:ℝ), (0:Vec (Fin n)))) q)
  have he : (fun z => fderiv ℝ (Function.uncurry A) (0,z) (1,0)) =ᶠ[nhds q]
      (chartPhaseGenerator C e ξ) := by
    filter_upwards [C.openU.mem_nhds hq] with z hz
    exact (genericProductPartialTime A 0 z
      ((chartLinePhaseJointSmoothAt C e ξ z hz).differentiableAt (by simp))).symm
  exact h.congr_of_eventuallyEq he.symm

theorem chartPhaseDerivativeAtZeroIdentity {k n : ℕ} (C : SphereChart (QIndex k) n)
    (e : QVec k) (ξ : Q4) (q w : Vec (Fin n)) (hq : q∈C.U) :
    fderiv ℝ (chartLinePhaseAction C e ξ 0) q w=w := by
  have h : chartLinePhaseAction C e ξ 0=ᶠ[nhds q] (fun p => p) := by
    filter_upwards [C.openU.mem_nhds hq] with p hp
    exact chartLinePhaseIdentity C e ξ p hp
  rw [h.fderiv_eq]
  simp

theorem chartPhaseDerivativeVariation {k n : ℕ} (C : SphereChart (QIndex k) n)
    (e : QVec k) (ξ : Q4) (q w : Vec (Fin n)) (hq : q∈C.U) :
    HasDerivAt (fun s => fderiv ℝ (chartLinePhaseAction C e ξ s) q w)
      (fderiv ℝ (chartPhaseGenerator C e ξ) q w) 0 := by
  let A := chartLinePhaseAction C e ξ
  let J := chartPhaseGenerator C e ξ
  let r := fun t : ℝ => q+t • w
  have hd := affineHasDerivAt q w 0
  have hs := chartLinePhaseJointSmoothAt C e ξ q hq
  have hs' : ContDiffAt ℝ ∞ (Function.uncurry A) (0,r 0) := by simpa [r] using hs
  obtain ⟨d,h1,h2⟩ := genericMixedPhaseTrajectoryDerivative A r 0 w hd hs'
  have hb : HasFDerivAt J (fderiv ℝ J q) (q+(0:ℝ) • w) := by rw [zero_smul,add_zero]; exact ((chartPhaseGeneratorSmooth C e ξ q hq).differentiableAt (by simp)).hasFDerivAt
  have h3 := hb.comp_hasDerivAt (0:ℝ) hd
  have hJ : d=fderiv ℝ J q w := h2.unique (by simpa [J,chartPhaseGenerator,r] using h3)
  rw [hJ] at h1
  simpa [r] using h1

theorem actualPhaseCotangentDerivative {k n : ℕ}
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (C : SphereChart (QIndex k) n) (e : QVec k) (he : qHerm e e=Q4.one)
    (ξ : Q4) (hξ : Q4.Imaginary ξ) (hu : Q4.sqNorm ξ=1)
    (q v w : Vec (Fin n)) (hq : q∈C.U) (hv : v≠0) :
    let L := chartEnergy F C
    let J := chartPhaseGenerator C e ξ
    let G := gMatrix L q v
    let S := chartMixedMatrix L q v
    dot (matrixAct G (fderiv ℝ J q v)+matrixAct S (J q)) w=
      -localMomentum L q v (fderiv ℝ J q w) := by
  let A := chartLinePhaseAction C e ξ
  let L := chartEnergy F C
  let J := chartPhaseGenerator C e ξ
  let qs := fun s => A s q
  let vs := fun s => fderiv ℝ (A s) q v
  let W := fun s => fderiv ℝ (A s) q w
  let P := fun s => localMomentum L (qs s) (vs s)
  have hq0 : qs 0=q := chartLinePhaseIdentity C e ξ q hq
  have hv0 : vs 0=v := chartPhaseDerivativeAtZeroIdentity C e ξ q v hq
  have hw0 : W 0=w := chartPhaseDerivativeAtZeroIdentity C e ξ q w hq
  have hp0 : P 0=localMomentum L q v := by simp [P,hq0,hv0]
  have hAs := chartLinePhaseJointSmoothAt C e ξ q hq
  have hqD : HasDerivAt qs (J q) 0 := by
    have hmap : DifferentiableAt ℝ (fun s : ℝ => (s,q)) 0 := by fun_prop
    exact ((hAs.differentiableAt (by simp)).comp 0 hmap).hasDerivAt
  have hvD : HasDerivAt vs (fderiv ℝ J q v) 0 := chartPhaseDerivativeVariation C e ξ q v hq
  have hwD : HasDerivAt W (fderiv ℝ J q w) 0 := chartPhaseDerivativeVariation C e ξ q w hq
  have hLs := actualChartEnergyJointSmooth F C q v hq hv
  have hP : DifferentiableAt ℝ P 0 := by
    have hs := (localMomentumJointSmooth L q v hLs).differentiableAt (by simp)
    rw [←hq0,←hv0] at hs
    exact hs.comp 0 (hqD.differentiableAt.prodMk hvD.differentiableAt)
  have hPL := actualMomentumVariationPairing L qs vs 0 (J q) (fderiv ℝ J q v) w
    hqD hvD (by rwa [hq0,hv0])
  rw [hq0,hv0] at hPL
  have hPV := hP.hasDerivAt.clm_apply (hasDerivAt_const (0:ℝ) w)
  have hEq := hPV.unique hPL
  simp only [map_zero,add_zero] at hEq
  have hpull : (fun s => P s (W s)) =ᶠ[nhds (0:ℝ)]
      (fun _ => localMomentum L q v w) := by
    obtain ⟨ε,hε,hprod⟩ := chartPhaseSafeProduct C e he ξ hξ hu q hq
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hε] with s hs
    have hsafe := hprod s hs q (Metric.mem_ball_self hε)
    have hnear : ∀ᶠ z in nhds q, qLinePhaseAct e ξ s (C.X z)∈C.X '' C.U := by
      filter_upwards [Metric.ball_mem_nhds q hε] with z hz
      exact (hprod s hs z hz).2
    have hq' : qs s∈C.U := chartInverseInDomain C _ hsafe.2
    have hinj := chartPhaseDerivativeInjective C e he ξ hξ hu s q hq hnear
    have hv' : vs s≠0 := fun h => hv (hinj (by simpa [vs] using h))
    have hinv : (fun z => L (A s q) (fderiv ℝ (A s) q z))=ᶠ[nhds v] (L q) :=
      Eventually.of_forall (fun z => chartLineLiftAtPhase F hF C e he ξ hξ hu s q z hq hnear)
    exact (localTangentLiftMomentum L (A s) q v w
      ((chartEnergySmoothAtVelocity F C q v hq hv).differentiableAt (by simp))
      ((chartEnergySmoothAtVelocity F C (qs s) (vs s) hq' hv').differentiableAt (by simp))
      hinv).symm
  have hD := hP.hasDerivAt.clm_apply hwD
  have hzero := hD.unique ((hasDerivAt_const (0:ℝ) (localMomentum L q v w)).congr_of_eventuallyEq hpull)
  rw [hw0,hp0] at hzero
  rw [hEq] at hzero
  change dot (matrixAct (gMatrix L q v) (fderiv ℝ J q v)+
    matrixAct (chartMixedMatrix L q v) (J q)) w=
    -localMomentum L q v (fderiv ℝ J q w)
  rw [dotAddLeft]
  simp only [dotAddLeft] at hzero
  linarith

end
end HomogeneousRanders
