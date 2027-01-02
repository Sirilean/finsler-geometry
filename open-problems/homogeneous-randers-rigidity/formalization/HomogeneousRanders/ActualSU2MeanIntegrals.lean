import HomogeneousRanders.ActualSU2BodyFlowEndpoint
import HomogeneousRanders.ActualSU2BodyTrace
import HomogeneousRanders.ActualSU2CriticalExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! Actual polar endpoint integrals of the body support.
The true spherical support gradient is bounded on the compact
unit body sphere. Its height derivative is dominated by the
integrable arcsine derivative, and the actual endpoint values
are obtained by the Lebesgue FTC with one-sided limits. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff Interval BigOperators
open Filter Topology Set MeasureTheory

def su2North : Vec (Fin 3) := fun i => if i.val=2 then 1 else 0
def su2South : Vec (Fin 3) := fun i => if i.val=2 then -1 else 0

theorem su2NorthUnit : dot su2North su2North=1 := by norm_num [su2North,dot,Fin.sum_univ_succ]
theorem su2SouthUnit : dot su2South su2South=1 := by norm_num [su2South,dot,Fin.sum_univ_succ]

theorem su2BodyDirectionAtNorth (θ : ℝ) : bodyDirection θ 1=su2North := by
  funext i
  fin_cases i <;> simp [bodyDirection,su2North]
theorem su2BodyDirectionAtSouth (θ : ℝ) : bodyDirection θ (-1)=su2South := by
  funext i
  fin_cases i <;> norm_num [bodyDirection,su2South]

theorem su2BodySphericalGradientBound (F : SphereMetric (QIndex 1)) :
    ∃ M : ℝ, 0≤M ∧ ∀ v, dot v v=1 → ‖su2BodySphericalGrad F v‖≤M := by
  have hc : ContinuousOn (fun v => ‖su2BodySphericalGrad F v‖) (roundTangentSphere (0:Vec (Fin 3))) := by
    intro v hv
    have h := actualSU2BodySupportSmooth F v ((su2BodySphereMember v).mp hv)
    have hg : ContDiffAt ℝ ∞ (su2BodyGrad F) v :=
      (roundGradientLinear (ι:=Fin 3)).toContinuousLinearMap.contDiff.contDiffAt.comp v
        (h.fderiv_right (by simp))
    have hd : ContDiffAt ℝ ∞ (fun w => dot w (su2BodyGrad F w)) v := by unfold dot;fun_prop
    have hs : ContDiffAt ℝ ∞ (su2BodySphericalGrad F) v := hg.sub (hd.smul contDiffAt_id)
    exact hs.continuousAt.norm.continuousWithinAt
  obtain ⟨w,hw,hmax⟩ := (roundTangentSphereCompact (0:Vec (Fin 3))).exists_isMaxOn su2BodySphereNonempty hc
  exact ⟨‖su2BodySphericalGrad F w‖,norm_nonneg _,fun v hv => hmax ((su2BodySphereMember v).mpr hv)⟩

theorem su2CylinderHeightCoordBound (θ z : ℝ) (hz : -1<z) (hz' : z<1) :
    coordSize (su2BodyHeight θ z)≤3/Real.sqrt (1-z^2) := by
  let r := Real.sqrt (1-z^2)
  have hp : 0<1-z^2 := by nlinarith
  have hr : 0<r := Real.sqrt_pos.mpr hp
  have hr2 : r^2=1-z^2 := Real.sq_sqrt hp.le
  have hrle : r≤1 := by nlinarith [sq_nonneg z]
  have hza : |z|≤1 := abs_le.mpr ⟨hz.le,hz'.le⟩
  unfold coordSize
  simp [su2BodyHeight,Fin.sum_univ_succ,r,abs_mul,abs_div,abs_of_pos hr]
  change |z|/r*|Real.cos θ|+(|z|/r*|Real.sin θ|+1)≤3/r
  apply (le_div_iff₀ hr).mpr
  have hc : |z| * |Real.cos θ|≤1 := by
    calc _ ≤ 1*1 := mul_le_mul hza (Real.abs_cos_le_one θ) (abs_nonneg _) (by norm_num)
         _ = 1 := by ring
  have hs : |z| * |Real.sin θ|≤1 := by
    calc _ ≤ 1*1 := mul_le_mul hza (Real.abs_sin_le_one θ) (abs_nonneg _) (by norm_num)
         _ = 1 := by ring
  field_simp [ne_of_gt hr]
  nlinarith

theorem actualSU2HeightDerivativeBound (F : SphereMetric (QIndex 1)) :
    ∃ M : ℝ, 0≤M ∧ ∀ θ z, -1<z → z<1 →
      |su2CylinderDHeight F θ z|≤M*(Real.sqrt (1-z^2))⁻¹ := by
  obtain ⟨C,hC,hbound⟩ := su2BodySphericalGradientBound F
  refine ⟨3*C,by positivity,?_⟩
  intro θ z hz hz'
  rw [(su2CylinderPartialReadouts F θ z hz hz').2]
  have h := dotIncrementBound (su2BodySphericalGrad F (bodyDirection θ z)) (su2BodyHeight θ z)
  have hcoord := su2CylinderHeightCoordBound θ z hz hz'
  have hnorm := hbound (bodyDirection θ z) (su2BodyDirectionUnit θ z hz hz')
  have hcs : 0≤coordSize (su2BodyHeight θ z) := by unfold coordSize;positivity
  calc
    _ ≤ ‖su2BodySphericalGrad F (bodyDirection θ z)‖*coordSize (su2BodyHeight θ z) := h
    _ ≤ C*(3/Real.sqrt (1-z^2)) := mul_le_mul hnorm hcoord hcs hC
    _ = _ := by ring

theorem arcsineEnvelopeIntegrable :
    IntervalIntegrable (fun z : ℝ => (Real.sqrt (1-z^2))⁻¹) volume (-1) 1 := by
  have hc : ContinuousOn Real.arcsin (Icc (-1:ℝ) 1) := Real.continuous_arcsin.continuousOn
  have hd : ∀ z∈Ioo (-1:ℝ) 1, HasDerivAt Real.arcsin ((Real.sqrt (1-z^2))⁻¹) z :=
    fun z hz => by simpa only [one_div] using Real.hasDerivAt_arcsin hz.1.ne' hz.2.ne
  have hpos : ∀ z∈Ioo (-1:ℝ) 1, 0≤(Real.sqrt (1-z^2))⁻¹ := by intro z hz;positivity
  have h := intervalIntegral.integrableOn_deriv_of_nonneg hc hd hpos
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1:ℝ)≤1)).mpr h

theorem actualSU2HeightEndpointIntegrals (F : SphereMetric (QIndex 1)) (θ : ℝ)
    (hI : IntervalIntegrable (su2CylinderDHeight F θ) volume (-1) 1)
    (hIh : IntervalIntegrable (fun z => su2CylinderSupport F (θ,z)*su2CylinderDHeight F θ z)
      volume (-1) 1) :
    (∫ z in (-1:ℝ)..1, su2CylinderDHeight F θ z)=bodySupport F su2North-bodySupport F su2South ∧
    (∫ z in (-1:ℝ)..1, su2CylinderSupport F (θ,z)*su2CylinderDHeight F θ z)=
      ((bodySupport F su2North)^2-(bodySupport F su2South)^2)/2 := by
  let H := fun z => su2CylinderSupport F (θ,z)
  have hds : ∀ z∈Ioo (-1:ℝ) 1, HasDerivAt H (su2CylinderDHeight F θ z) z := by
    intro z hz
    have h := (su2CylinderSupportSmooth F θ z hz.1 hz.2).differentiableAt (by simp)
    have hd : HasDerivAt (fun r : ℝ => (θ,r)) (0,1) z :=
      (hasDerivAt_const z θ).prodMk (hasDerivAt_id z)
    exact h.hasFDerivAt.comp_hasDerivAt z hd
  have hdir : Continuous (fun z => bodyDirection θ z) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [bodyDirection] <;> fun_prop
  have h0 : ContinuousAt H (-1) := by
    have hS := (actualSU2BodySupportSmooth F su2South su2SouthUnit).continuousAt
    rw [←su2BodyDirectionAtSouth θ] at hS
    exact hS.comp hdir.continuousAt
  have h1 : ContinuousAt H 1 := by
    have hS := (actualSU2BodySupportSmooth F su2North su2NorthUnit).continuousAt
    rw [←su2BodyDirectionAtNorth θ] at hS
    exact hS.comp hdir.continuousAt
  have hf0 : H (-1)=bodySupport F su2South := by simp [H,su2CylinderSupport,su2BodyDirectionAtSouth]
  have hf1 : H 1=bodySupport F su2North := by simp [H,su2CylinderSupport,su2BodyDirectionAtNorth]
  have hlen : (-1:ℝ)<1 := by norm_num
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hlen hds hI
    (h0.tendsto.mono_left nhdsWithin_le_nhds) (h1.tendsto.mono_left nhdsWithin_le_nhds)
  have hFTC2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hlen
    (f:=fun z => (H z)^2/2)
    (fun z hz => show HasDerivAt (fun z => (H z)^2/2) (H z*su2CylinderDHeight F θ z) z from by
      convert ((hds z hz).pow 2).div_const 2 using 1; ring)
    hIh (((h0.pow 2).div_const 2).tendsto.mono_left nhdsWithin_le_nhds)
    (((h1.pow 2).div_const 2).tendsto.mono_left nhdsWithin_le_nhds)
  rw [hf0,hf1] at hFTC hFTC2
  exact ⟨hFTC,by linarith⟩

end
end HomogeneousRanders
