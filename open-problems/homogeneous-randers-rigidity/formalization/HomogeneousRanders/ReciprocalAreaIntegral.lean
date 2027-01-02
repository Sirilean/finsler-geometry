import HomogeneousRanders.Algebra
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Exact reciprocal-area integral, using an explicit arctangent
primitive and its two one-sided limits. This avoids a black-box
diagonalization or numerical integration certificate. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set MeasureTheory
open scoped Interval

def reciprocalAreaQ (a d t : ℝ) : ℝ :=
  (Real.cos t+a*Real.sin t)^2+(d*Real.sin t)^2

theorem reciprocalAreaQPositive (a d t : ℝ) (hd : 0<d) :
    0<reciprocalAreaQ a d t := by
  unfold reciprocalAreaQ
  by_contra! h
  have h1 : (d*Real.sin t)^2=0 := by nlinarith [sq_nonneg (Real.cos t+a*Real.sin t)]
  have hs : Real.sin t=0 := by
    have h2 : d*Real.sin t=0 := by nlinarith [sq_nonneg (d*Real.sin t)]
    exact (mul_eq_zero.mp h2).resolve_left (ne_of_gt hd)
  simp [hs] at h
  nlinarith [Real.sin_sq_add_cos_sq t]

def reciprocalAreaPrimitive (a d t : ℝ) : ℝ :=
  -Real.arctan ((Real.cos t+a*Real.sin t)/(d*Real.sin t))/d

theorem reciprocalAreaPrimitiveDerivative (a d t : ℝ) (hd : 0<d)
    (ht : 0<t) (ht' : t<Real.pi) :
    HasDerivAt (reciprocalAreaPrimitive a d) (1/reciprocalAreaQ a d t) t := by
  have hs : 0<Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht ht'
  have hden : d*Real.sin t≠0 := ne_of_gt (mul_pos hd hs)
  have hnum := (Real.hasDerivAt_cos t).add ((Real.hasDerivAt_sin t).const_mul a)
  have hdiv := hnum.div ((Real.hasDerivAt_sin t).const_mul d) hden
  have h := ((Real.hasDerivAt_arctan _).comp t hdiv).neg.div_const d
  convert h using 1
  unfold reciprocalAreaQ
  simp only [Pi.div_apply, Pi.add_apply]
  field_simp [ne_of_gt hd,ne_of_gt hs,hden,ne_of_gt (reciprocalAreaQPositive a d t hd)]
  nlinarith [Real.sin_sq_add_cos_sq t,
    congrArg (fun z => z*d^2*(Real.sin t)^2) (Real.sin_sq_add_cos_sq t)]

theorem reciprocalAreaPrimitiveLeft (a d : ℝ) (hd : 0<d) :
    Tendsto (reciprocalAreaPrimitive a d) (𝓝[>] (0:ℝ)) (𝓝 (-Real.pi/(2*d))) := by
  let X := fun t => Real.cos t+a*Real.sin t
  let Y := fun t => d*Real.sin t
  have hX : Continuous X := by unfold X; fun_prop
  have hY : Continuous Y := by unfold Y; fun_prop
  have hX0 : X 0=1 := by simp [X]
  have hY0 : Y 0=0 := by simp [Y]
  have hc : Tendsto (fun t => Y t/X t) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
    have h := hY.continuousAt.div hX.continuousAt (by rw [hX0]; norm_num)
    simpa [ContinuousWithinAt, Pi.div_apply,hX0,hY0] using h.continuousWithinAt (s:=Ioi (0:ℝ))
  have hxpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<X t :=
    hX.continuousAt.continuousWithinAt.eventually (lt_mem_nhds (show 0 < X 0 by rw [hX0]; norm_num))
  have hnear : ∀ᶠ t in 𝓝[>] (0:ℝ), t∈Ioo (0:ℝ) Real.pi :=
    Ioo_mem_nhdsGT Real.pi_pos
  have he : reciprocalAreaPrimitive a d =ᶠ[𝓝[>] (0:ℝ)]
      (fun t => -(Real.pi/2-Real.arctan (Y t/X t))/d) := by
    filter_upwards [hxpos,hnear] with t ht hti
    have hy : 0<Y t := mul_pos hd (Real.sin_pos_of_pos_of_lt_pi hti.1 hti.2)
    have harg : 0<Y t/X t := div_pos hy ht
    have h := Real.arctan_inv_of_pos harg
    rw [inv_div] at h
    change -Real.arctan (X t/Y t)/d=_
    rw [h]
  have hA := (Real.continuous_arctan.continuousAt.tendsto.comp hc)
  have hl := (((tendsto_const_nhds (x := Real.pi/2)).sub hA).neg.div_const d)
  have hl' : Tendsto _ _ _ := hl
  have ht := hl'.congr' he.symm
  simpa [Real.arctan_zero,neg_div,div_div] using ht

theorem reciprocalAreaPrimitiveRight (a d : ℝ) (hd : 0<d) :
    Tendsto (reciprocalAreaPrimitive a d) (𝓝[<] Real.pi) (𝓝 (Real.pi/(2*d))) := by
  let X := fun t => Real.cos t+a*Real.sin t
  let Y := fun t => d*Real.sin t
  have hX : Continuous X := by unfold X; fun_prop
  have hY : Continuous Y := by unfold Y; fun_prop
  have hXp : X Real.pi= -1 := by simp [X]
  have hYp : Y Real.pi=0 := by simp [Y]
  have hc : Tendsto (fun t => Y t/X t) (𝓝[<] Real.pi) (𝓝 (0:ℝ)) := by
    have h := hY.continuousAt.div hX.continuousAt (by rw [hXp]; norm_num)
    simpa [ContinuousWithinAt, Pi.div_apply,hXp,hYp] using h.continuousWithinAt (s:=Iio Real.pi)
  have hxneg : ∀ᶠ t in 𝓝[<] Real.pi, X t<0 :=
    hX.continuousAt.continuousWithinAt.eventually (gt_mem_nhds (show X Real.pi < 0 by rw [hXp]; norm_num))
  have hnear : ∀ᶠ t in 𝓝[<] Real.pi, t∈Ioo (0:ℝ) Real.pi :=
    Ioo_mem_nhdsLT Real.pi_pos
  have he : reciprocalAreaPrimitive a d =ᶠ[𝓝[<] Real.pi]
      (fun t => -(-(Real.pi/2)-Real.arctan (Y t/X t))/d) := by
    filter_upwards [hxneg,hnear] with t ht hti
    have hy : 0<Y t := mul_pos hd (Real.sin_pos_of_pos_of_lt_pi hti.1 hti.2)
    have harg : Y t/X t<0 := div_neg_of_pos_of_neg hy ht
    have h := Real.arctan_inv_of_neg harg
    rw [inv_div] at h
    change -Real.arctan (X t/Y t)/d=_
    rw [h]
  have hA := (Real.continuous_arctan.continuousAt.tendsto.comp hc)
  have hl := (((tendsto_const_nhds (x := -(Real.pi/2))).sub hA).neg.div_const d)
  have hl' : Tendsto _ _ _ := hl
  have ht := hl'.congr' he.symm
  simpa [Real.arctan_zero,div_div] using ht

theorem reciprocalAreaIntegralExact (a d : ℝ) (hd : 0<d) :
    ∫ t in (0:ℝ)..Real.pi, 1/reciprocalAreaQ a d t=Real.pi/d := by
  have hc : Continuous (reciprocalAreaQ a d) := by unfold reciprocalAreaQ; fun_prop
  have hci : Continuous (fun t => 1/reciprocalAreaQ a d t) :=
    continuous_const.div hc (fun t => ne_of_gt (reciprocalAreaQPositive a d t hd))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto Real.pi_pos
    (fun t ht => reciprocalAreaPrimitiveDerivative a d t hd ht.1 ht.2)
    (hci.intervalIntegrable _ _) (reciprocalAreaPrimitiveLeft a d hd) (reciprocalAreaPrimitiveRight a d hd)
  rw [h]
  field_simp [ne_of_gt hd]
  ring

end
end HomogeneousRanders
