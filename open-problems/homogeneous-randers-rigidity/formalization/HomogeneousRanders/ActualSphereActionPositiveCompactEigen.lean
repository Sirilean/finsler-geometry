import HomogeneousRanders.ActualSphereActionFiniteRepresentationReduction
import Mathlib.Analysis.InnerProductSpace.Symmetric

/-! Compact positive operators admit a nonzero eigenvector.
Version 4.24 has finite-dimensional spectral theory but
leaves the compact case open. The positive quadratic form
gives Cauchy--Schwarz; this controls the operator norm and the
residual of maximizing Rayleigh vectors. Compactness then
provides a convergent image subsequence. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def actualPositiveQuadratic (T:E→L[ℝ]E) (x:E):ℝ:=inner ℝ (T x) x

theorem actualPositiveQuadratic_cauchy (T:E→L[ℝ]E)
    (hSym:T.toLinearMap.IsSymmetric) (hPos:∀ x,0≤actualPositiveQuadratic T x)
    (x y:E):
    (inner ℝ (T x) y)^2≤actualPositiveQuadratic T x*actualPositiveQuadratic T y:=by
  let A:=actualPositiveQuadratic T x
  let B:=inner ℝ (T x) y
  let C:=actualPositiveQuadratic T y
  have hPoly:∀ t:ℝ,0≤A+2*t*B+t^2*C:=by
    intro t
    have H:=hPos (x+t • y)
    unfold actualPositiveQuadratic at H
    have hs : inner ℝ (T y) x = inner ℝ (T x) y := (hSym y x).trans (real_inner_comm _ _)
    rw [map_add,map_smul,inner_add_left,inner_add_right,inner_add_right,
      real_inner_smul_right,real_inner_smul_left,real_inner_smul_left,
      real_inner_smul_right,hs] at H
    unfold A B C actualPositiveQuadratic
    nlinarith
  have hA:0≤A:=hPos x
  have hC:0≤C:=hPos y
  change B^2 ≤ A*C
  by_cases hC0:C=0
  · by_contra h
    have hB:B≠0:=by intro h0;rw [h0,hC0,mul_zero] at h;norm_num at h
    have H:=hPoly (-(A+1)/(2*B))
    rw [hC0,mul_zero,add_zero] at H
    have HH:2*(-(A+1)/(2*B))*B=-(A+1):=by field_simp [hB]
    rw [HH] at H
    linarith
  · have hCp:0<C:=lt_of_le_of_ne hC (Ne.symm hC0)
    have H:=hPoly (-B/C)
    have HH:(A+2*(-B/C)*B+(-B/C)^2*C)*C=A*C-B^2:=by field_simp [hC0];ring
    have h:=mul_nonneg H hC
    rw [HH] at h
    linarith

theorem actualPositiveQuadratic_scale (T:E→L[ℝ]E) (t:ℝ) (x:E):
    actualPositiveQuadratic T (t • x)=t^2*actualPositiveQuadratic T x:=by
  unfold actualPositiveQuadratic
  rw [map_smul,real_inner_smul_left,real_inner_smul_right]
  ring

theorem actualPositiveQuadratic_rayleighBound (T:E→L[ℝ]E)
    (M:ℝ) (hM:∀ x:E,‖x‖=1→actualPositiveQuadratic T x≤M):
    ∀ x:E,actualPositiveQuadratic T x≤M*‖x‖^2:=by
  intro x
  by_cases hx:x=0
  · subst x;simp [actualPositiveQuadratic]
  · let y:=‖x‖⁻¹ • x
    have hy:‖y‖=1:=by unfold y;rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have h:=hM y hy
    have he:‖x‖ • y=x:=by unfold y;rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]
    conv_lhs => rw [←he,actualPositiveQuadratic_scale]
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg ‖x‖)]

theorem actualPositiveCompact_residualBound (T:E→L[ℝ]E)
    (hSym:T.toLinearMap.IsSymmetric) (hPos:∀ x,0≤actualPositiveQuadratic T x)
    (M:ℝ) (hMp:0<M) (hM:∀ x:E,‖x‖=1→actualPositiveQuadratic T x≤M)
    (x:E) (hx:‖x‖=1):
    ‖T x-M • x‖^2≤M*(M-actualPositiveQuadratic T x):=by
  have hCS:=actualPositiveQuadratic_cauchy T hSym hPos x (T x)
  have hY:=actualPositiveQuadratic_rayleighBound T M hM (T x)
  have h0:0≤actualPositiveQuadratic T x:=hPos x
  have hTx:‖T x‖^2≤M*actualPositiveQuadratic T x:=by
    by_cases h:T x=0
    · rw [h,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg hMp.le h0
    · rw [real_inner_self_eq_norm_sq] at hCS
      have H:=hCS.trans (mul_le_mul_of_nonneg_left hY h0)
      have hp:0<‖T x‖^2:=sq_pos_of_pos (norm_pos_iff.mpr h)
      by_contra hn
      have hc: M*actualPositiveQuadratic T x<‖T x‖^2:=lt_of_not_ge hn
      have hh:=mul_lt_mul_of_pos_right hc hp
      nlinarith
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos hMp,hx,mul_one,
    real_inner_smul_right]
  unfold actualPositiveQuadratic at hTx ⊢
  nlinarith

end
end HomogeneousRanders
