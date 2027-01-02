import HomogeneousRanders.ActualSphereActionMatrixLieAlgebra

/-! Limits of normalized logarithms of genuinely small group
elements are one-parameter directions. For each nonnegative
time take the actual natural integer part of time divided by
the logarithm norm; the powers converge to the corresponding
exponential. Negative time uses the inverse exponential.
No local Lie subgroup theorem is presupposed. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology

variable {A:Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem actualMatrixRoundedTime_tendsto (r:ℕ→ℝ) (hr:∀ n,0<r n)
    (hlim:Tendsto r atTop (nhds 0)) (t:ℝ) (ht:0≤t):
    Tendsto (fun n:ℕ=>(Nat.floor (t/r n):ℝ)*r n) atTop (nhds t):=by
  have hB:∀ n,(Nat.floor (t/r n):ℝ)*r n≤t ∧
      t-r n≤(Nat.floor (t/r n):ℝ)*r n:=by
    intro n
    have hC:0≤t/r n:=div_nonneg ht (hr n).le
    have hlo:=Nat.floor_le hC
    have hup:=Nat.lt_floor_add_one (t/r n)
    have H1: (Nat.floor (t/r n):ℝ)*r n≤t:=(le_div_iff₀ (hr n)).mp hlo
    have H2:t<((Nat.floor (t/r n):ℝ)+1)*r n:=(div_lt_iff₀ (hr n)).mp hup
    exact ⟨H1,by linarith⟩
  have hLower:Tendsto (fun n=>t-r n) atTop (nhds t):=by simpa using (tendsto_const_nhds (x:=t)).sub hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hLower tendsto_const_nhds
    (fun n=>(hB n).2) (fun n=>(hB n).1)

theorem actualMatrixNormalizedLimit_nonnegativeTime (H:Set A) (hH:IsClosed H)
    (h1:(1:A)∈H) (hMul:∀ x∈H,∀ y∈H,x*y∈H)
    (z:ℕ→A) (hz:∀ n,z n≠0)
    (hlim:Tendsto z atTop (nhds 0))
    (hExp:∀ n,NormedSpace.exp ℝ (z n)∈H)
    (v:A) (hv:Tendsto (fun n=>‖z n‖⁻¹ • z n) atTop (nhds v))
    (t:ℝ) (ht:0≤t):
    NormedSpace.exp ℝ (t • v)∈H:=by
  let r:=fun n=>‖z n‖
  have hr:∀ n,0<r n:=fun n=>norm_pos_iff.mpr (hz n)
  have hrLim:Tendsto r atTop (nhds 0):=by simpa [r] using hlim.norm
  let k:=fun n=>Nat.floor (t/r n)
  have hTimes:=actualMatrixRoundedTime_tendsto r hr hrLim t ht
  have hScaled:Tendsto (fun n=> (k n) • z n) atTop (nhds (t • v)):=by
    have H:=hTimes.smul hv
    have he:∀ n,((k n:ℝ)*r n) • (r n)⁻¹ • z n=(k n) • z n:=by
      intro n
      rw [smul_smul,mul_assoc,mul_inv_cancel₀ (hr n).ne',mul_one,Nat.cast_smul_eq_nsmul]
    convert H using 1
    funext n
    exact (he n).symm
  have hExpScaled:∀ n,NormedSpace.exp ℝ ((k n) • z n)∈H:=by
    intro n
    rw [NormedSpace.exp_nsmul]
    have hp:∀ m:ℕ,(NormedSpace.exp ℝ (z n))^m∈H:=by
      intro m
      induction m with
      | zero=>simpa using h1
      | succ m ih=>rw [pow_succ];exact hMul _ ih _ (hExp n)
    exact hp (k n)
  exact hH.mem_of_tendsto ((NormedSpace.exp_continuous (𝕂:=ℝ) (𝔸:=A)).continuousAt.tendsto.comp hScaled)
    (Eventually.of_forall hExpScaled)

theorem actualMatrixNormalizedLimit_oneParameter (H:Set A) (hH:IsClosed H)
    (h1:(1:A)∈H) (hMul:∀ x∈H,∀ y∈H,x*y∈H)
    (z:ℕ→A) (hz:∀ n,z n≠0)
    (hlim:Tendsto z atTop (nhds 0))
    (hExp:∀ n,NormedSpace.exp ℝ (z n)∈H)
    (hExpNeg:∀ n,NormedSpace.exp ℝ (-z n)∈H)
    (v:A) (hv:Tendsto (fun n=>‖z n‖⁻¹ • z n) atTop (nhds v)):
    v∈actualMatrixOneParameterDirections H:=by
  intro t
  by_cases ht:0≤t
  · exact actualMatrixNormalizedLimit_nonnegativeTime H hH h1 hMul z hz hlim hExp v hv t ht
  · have hNegLim:Tendsto (fun n=>-z n) atTop (nhds 0):=by simpa using hlim.neg
    have hNegV:Tendsto (fun n=>‖-z n‖⁻¹ • -z n) atTop (nhds (-v)):=by simpa only [norm_neg,smul_neg] using hv.neg
    have H:=actualMatrixNormalizedLimit_nonnegativeTime H hH h1 hMul (fun n=>-z n)
      (fun n=>neg_ne_zero.mpr (hz n)) hNegLim hExpNeg (-v) hNegV (-t) (by linarith)
    simpa [neg_smul,smul_neg] using H

end
end HomogeneousRanders
