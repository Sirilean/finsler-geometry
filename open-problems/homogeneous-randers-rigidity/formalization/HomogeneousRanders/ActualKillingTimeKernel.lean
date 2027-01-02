import HomogeneousRanders.ActualFiniteJetTimeConvolution
import Mathlib.MeasureTheory.Group.Integral

/-! A nonnegative smooth normalized time kernel, with prescribed
arbitrarily short support, and the exact shift identity for an
actual one-parameter sphere isometry group. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff

theorem actualSmoothTimeKernel (ε : ℝ) (hε : 0<ε) :
    ∃ ρ : ℝ→ℝ,ContDiff ℝ ∞ ρ ∧ (∀ t,0≤ρ t) ∧
      (∀ t,ε≤|t|→ρ t=0) ∧ (∫ t,ρ t)=1 := by
  let b : ContDiffBump (0:ℝ) := ⟨ε/2,ε,by linarith,by linarith⟩
  have hI : Integrable (b : ℝ→ℝ) := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hP : 0<∫ t,b t := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => b.nonneg) hI).mpr
    rw [b.support_eq]
    exact Metric.isOpen_ball.measure_pos volume ⟨0,Metric.mem_ball_self hε⟩
  let ρ := fun t=>(∫ s,b s)⁻¹*b t
  refine ⟨ρ,contDiff_const.mul b.contDiff,fun t=>mul_nonneg (inv_nonneg.mpr hP.le) (b.nonneg),?_,?_⟩
  · intro t ht
    have hn : t∉Function.support b := by
      rw [b.support_eq,Metric.mem_ball,Real.dist_eq,sub_zero]
      exact not_lt_of_ge ht
    simp [ρ,Function.notMem_support.mp hn]
  · rw [show (∫ t,ρ t)=∫ t,(∫ s,b s)⁻¹ • b t from rfl,integral_smul,smul_eq_mul,inv_mul_cancel₀ hP.ne']

theorem actualKillingTimeKernelShift {n : ℕ} {F : SphereMetric (Fin (n+1))}
    (X : KillingVariation F) (ρ : ℝ→ℝ) (t : ℝ) (z : Vec (Fin (n+1))) (hz : OnSphere z) :
    (∫ r,ρ r • (X.flow r).f ((X.flow t).f z))=
      ∫ r,ρ (r-t) • (X.flow r).f z := by
  let g := fun r=>ρ (r-t) • (X.flow r).f z
  have h := integral_add_right_eq_self (μ:=volume) g t
  have he : (fun r=>ρ r • (X.flow r).f ((X.flow t).f z))=(fun r=>g (r+t)) := by
    funext r
    simp only [g,add_sub_cancel_right]
    rw [X.groupLaw r t z hz]
  rw [he]
  exact h

theorem actualKillingTimeKernelWindow {n : ℕ} {F : SphereMetric (Fin (n+1))}
    (X : KillingVariation F) (ρ : ℝ→ℝ) (ε : ℝ) (hε : 0<ε)
    (hρ : ∀ r,ε≤|r|→ρ r=0) (t : ℝ) (ht : |t|<ε)
    (z : Vec (Fin (n+1))) (hz : OnSphere z) :
    (∫ r in Icc (-2*ε) (2*ε),ρ r • (X.flow r).f ((X.flow t).f z))=
      ∫ r in Icc (-2*ε) (2*ε),ρ (r-t) • (X.flow r).f z := by
  have hLeft : ∀ r : ℝ,r∉Icc (-2*ε) (2*ε)→ρ r • (X.flow r).f ((X.flow t).f z)=0 := by
    intro r hr
    have h : ε≤|r| := by
      rw [mem_Icc,not_and_or,not_le,not_le] at hr
      rcases hr with h|h
      · rw [abs_of_neg (by linarith)]
        linarith
      · rw [abs_of_pos (by linarith)]
        linarith
    rw [hρ r h,zero_smul]
  have hRight : ∀ r : ℝ,r∉Icc (-2*ε) (2*ε)→ρ (r-t) • (X.flow r).f z=0 := by
    intro r hr
    have h : ε≤|r-t| := by
      have ht' := abs_lt.mp ht
      rw [mem_Icc,not_and_or,not_le,not_le] at hr
      rcases hr with h|h
      · rw [abs_of_neg (by linarith)]
        linarith
      · rw [abs_of_pos (by linarith)]
        linarith
    rw [hρ _ h,zero_smul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hLeft,
    setIntegral_eq_integral_of_forall_compl_eq_zero hRight]
  exact actualKillingTimeKernelShift X ρ t z hz

end
end HomogeneousRanders
