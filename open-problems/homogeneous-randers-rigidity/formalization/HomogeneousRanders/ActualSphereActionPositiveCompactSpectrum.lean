import HomogeneousRanders.ActualSphereActionPositiveCompactEigen
import Mathlib.Analysis.Normed.Operator.Compact

/-! A nonzero compact positive self-adjoint operator has a
strictly positive eigenvalue. This proof supplies the specific
infinite-dimensional spectral step absent in mathlib v4.24;
it uses a compact subsequence and the already proved Rayleigh
residual bound instead of assuming the theorem. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped RealInnerProductSpace

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem actualPositiveCompact_exists_positiveEigen
    (T:E→L[ℝ]E) (hCompact:IsCompactOperator T)
    (hSym:T.toLinearMap.IsSymmetric) (hPos:∀ x,0≤actualPositiveQuadratic T x)
    (hT:T≠0):
    ∃ «λ»:ℝ,0<«λ» ∧ ∃ v:E,‖v‖=1 ∧ T v=«λ» • v:=by
  have hq:∃ x:E,0<actualPositiveQuadratic T x:=by
    by_contra H
    push_neg at H
    have hz:∀ x:E,actualPositiveQuadratic T x=0:=fun x=>le_antisymm (H x) (hPos x)
    apply hT
    ext x
    have h:=actualPositiveQuadratic_cauchy T hSym hPos x (T x)
    rw [hz x,hz (T x),zero_mul,real_inner_self_eq_norm_sq] at h
    have h0 : ‖T x‖=0 := by
      by_contra hn
      exact (not_lt_of_ge h) (sq_pos_of_pos (sq_pos_of_ne_zero hn))
    simpa using h0
  obtain ⟨w,hw⟩:=hq
  have hw0:w≠0:=by intro h;rw [h] at hw;norm_num [actualPositiveQuadratic] at hw
  let u:=‖w‖⁻¹ • w
  have hu:‖u‖=1:=by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  have huP:0<actualPositiveQuadratic T u:=by
    unfold u
    rw [actualPositiveQuadratic_scale]
    positivity
  let S:Set ℝ:=actualPositiveQuadratic T '' sphere (0:E) 1
  have hS:S.Nonempty:=⟨_,u,by simpa [mem_sphere,dist_zero_right] using hu,rfl⟩
  have hSb:BddAbove S:=⟨‖T‖,by
    rintro a ⟨v,hv,rfl⟩
    have hv1:‖v‖=1:=by simpa [mem_sphere,dist_zero_right] using hv
    have H:=real_inner_le_norm (T v) v
    have Hd:=T.le_opNorm v
    unfold actualPositiveQuadratic
    rw [hv1,mul_one] at H Hd
    exact H.trans Hd⟩
  let M:=sSup S
  have hM:∀ x:E,‖x‖=1→actualPositiveQuadratic T x≤M:=fun x hx=>
    le_csSup hSb ⟨x,by simpa [mem_sphere,dist_zero_right] using hx,rfl⟩
  have hMp:0<M:=lt_of_lt_of_le huP (hM u hu)
  have hSeq:∀ k:ℕ,∃ x:E,‖x‖=1 ∧ M-((k:ℝ)+1)⁻¹<actualPositiveQuadratic T x:=by
    intro k
    obtain ⟨d,hd,hdk⟩:=exists_lt_of_lt_csSup hS
      (show M-((k:ℝ)+1)⁻¹<M from sub_lt_self M (by positivity))
    obtain ⟨x,hx,rfl⟩:=hd
    exact ⟨x,by simpa [mem_sphere,dist_zero_right] using hx,hdk⟩
  choose v hv hqv using hSeq
  have hRes:∀ k:ℕ,‖T (v k)-M • v k‖^2≤M*((k:ℝ)+1)⁻¹:=by
    intro k
    exact (actualPositiveCompact_residualBound T hSym hPos M hMp hM (v k) (hv k)).trans
      (mul_le_mul_of_nonneg_left (by linarith [hqv k]) hMp.le)
  have hRlim:Tendsto (fun k:ℕ=>‖T (v k)-M • v k‖^2) atTop (nhds 0):=by
    have ht:Tendsto (fun k:ℕ=>((k:ℝ)+1)⁻¹) atTop (nhds 0):=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun k : ℕ => M*((k:ℝ)+1)⁻¹) atTop (nhds 0) by simpa using ht.const_mul M)
    · intro k;positivity
    · exact hRes
  have hRnorm:Tendsto (fun k:ℕ=>‖T (v k)-M • v k‖) atTop (nhds 0):=by
    have H: Tendsto (fun k:ℕ=>Real.sqrt (‖T (v k)-M • v k‖^2)) atTop (nhds (Real.sqrt 0)):=
      Real.continuous_sqrt.continuousAt.tendsto.comp hRlim
    simpa [Real.sqrt_sq (norm_nonneg _)] using H
  have hRzero:Tendsto (fun k:ℕ=>T (v k)-M • v k) atTop (nhds 0):=
    tendsto_zero_iff_norm_tendsto_zero.mpr hRnorm
  obtain ⟨K,hK,hTK⟩:=hCompact.image_closedBall_subset_compact 1
  have hKv:∀ k,T (v k)∈K:=fun k=>hTK ⟨v k,by simp [mem_closedBall,dist_zero_right,hv k],rfl⟩
  obtain ⟨y,hy,φ,hφ,hlim⟩:=hK.isSeqCompact hKv
  have hResSub:Tendsto (fun k=>T (v (φ k))-M • v (φ k)) atTop (nhds 0):=
    hRzero.comp hφ.tendsto_atTop
  have hvlim:Tendsto (fun k=>v (φ k)) atTop (nhds (M⁻¹ • y)):=by
    have H: Tendsto (fun k=>M⁻¹ • (T (v (φ k))-(T (v (φ k))-M • v (φ k)))) atTop
        (nhds (M⁻¹ • (y-0))):=tendsto_const_nhds.smul (hlim.sub hResSub)
    simpa [sub_sub_cancel,smul_smul,inv_mul_cancel₀ hMp.ne',one_smul] using H
  obtain ⟨w₀, hw₀⟩ := cauchySeq_tendsto_of_complete hvlim.cauchySeq
  have hwEq : w₀ = M⁻¹ • y := tendsto_nhds_unique hw₀ hvlim
  rw [hwEq] at hw₀
  have hNorm:Tendsto (fun k=>‖v (φ k)‖) atTop (nhds ‖M⁻¹ • y‖):=
    continuous_norm.continuousAt.tendsto.comp hw₀
  have hUnit:‖M⁻¹ • y‖=1:=tendsto_nhds_unique hNorm (by simp [hv])
  have hY:T (M⁻¹ • y)=y:=tendsto_nhds_unique (T.continuous.continuousAt.tendsto.comp hw₀) hlim
  refine ⟨M,hMp,M⁻¹ • y,hUnit,?_⟩
  rw [hY,smul_smul,mul_inv_cancel₀ hMp.ne',one_smul]

end
end HomogeneousRanders
