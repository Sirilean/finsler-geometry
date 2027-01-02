import HomogeneousRanders.AbstractActualTerminalIndicatrix
import HomogeneousRanders.ActualRadialEndpointNearZero

/-! A smooth-off-zero positive homogeneous coordinate gauge is
globally Lipschitz in finite dimension. Its actual derivative
has degree zero and is bounded on the compact Euclidean sphere.
A segment meeting the origin is handled by direct positive
homogeneity, with no differentiability at zero assumption. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff

theorem abstractGaugeSmoothLipschitz {n : ℕ} (hne : 1≤n) (N : CollapseGauge n)
    (hS : ∀ v,v≠0→ContDiffAt ℝ ∞ N.N v) :
    ∃ M : ℝ,0<M ∧ (∀ v,N.N v≤M*‖v‖) ∧
      ∀ v w,|N.N v-N.N w|≤M*‖v-w‖ := by
  have _dim : 1≤n := hne
  let E := Vec (Fin n)
  let S : Set E := Metric.sphere 0 1
  have hSc : IsCompact S := isCompact_sphere _ _
  have hsne : ∀ z∈S,z≠0 := fun z hz h=>by simp [S,h] at hz
  have hD : ContinuousOn (fderiv ℝ N.N) S := by
    intro z hz
    exact ((hS z (hsne z hz)).fderiv_right (m:=∞) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := hSc.exists_bound_of_continuousOn N.continuousN.continuousOn
  obtain ⟨C,hC⟩ := hSc.exists_bound_of_continuousOn hD
  let M := max (max B C) 1
  have hM : 0<M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hB' : B≤M := (le_max_left _ _).trans (le_max_left _ _)
  have hC' : C≤M := (le_max_right _ _).trans (le_max_left _ _)
  have hscale : ∀ z,z≠0→∀ r:ℝ,0<r→fderiv ℝ N.N (r • z)=fderiv ℝ N.N z := by
    intro z hz r hr
    have h1 := ((hS (r • z) (smul_ne_zero hr.ne' hz)).differentiableAt (by simp)).hasFDerivAt.comp z
      ((r • ContinuousLinearMap.id ℝ E).hasFDerivAt)
    have h2 := ((hS z hz).differentiableAt (by simp)).hasFDerivAt.const_smul r
    have he : (fun x : E=>N.N (r • x))=(fun x=>r • N.N x) :=
      funext (fun x=>N.homogeneousN x r hr)
    have hh := h1.unique (show HasFDerivAt (fun x : E=>N.N (r • x)) (r • fderiv ℝ N.N z) z by rw [he];exact h2)
    apply ContinuousLinearMap.ext; intro a
    have h := congrArg (fun D : E→L[ℝ]ℝ=>D a) hh
    change fderiv ℝ N.N (r • z) (r • a) = r • (fderiv ℝ N.N z a) at h
    rw [map_smul,smul_eq_mul,smul_eq_mul] at h
    exact mul_left_cancel₀ hr.ne' h
  have hnorm : ∀ z,z≠0→‖fderiv ℝ N.N z‖≤M := by
    intro z hz
    have hr : 0<‖z‖ := norm_pos_iff.mpr hz
    let u := ‖z‖⁻¹ • z
    have hu : u∈S := by
      change dist u 0=1
      rw [dist_zero_right]
      dsimp [u]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']
    have he : ‖z‖ • u=z := by dsimp [u];rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    rw [←he,hscale u (hsne u hu) ‖z‖ hr]
    exact (hC u hu).trans hC'
  have hup : ∀ z,N.N z≤M*‖z‖ := by
    intro z
    by_cases hz : z=0
    · simp [hz,N.zeroN]
    have hr : 0<‖z‖ := norm_pos_iff.mpr hz
    let u := ‖z‖⁻¹ • z
    have hu : u∈S := by
      change dist u 0=1
      rw [dist_zero_right]
      dsimp [u]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']
    have he : ‖z‖ • u=z := by dsimp [u];rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    have hn : N.N u≤M := (le_abs_self _).trans ((show |N.N u| ≤ B by simpa [Real.norm_eq_abs] using hB u hu).trans hB')
    calc
      N.N z=‖z‖*N.N u:=(congrArg N.N he.symm).trans (N.homogeneousN u _ hr)
      _≤‖z‖*M:=mul_le_mul_of_nonneg_left hn hr.le
      _=M*‖z‖:=mul_comm _ _
  refine ⟨M,hM,hup,?_⟩
  intro v w
  have hnonneg : ∀ z,0≤N.N z := by
    intro z;by_cases h:z=0
    · simp [h,N.zeroN]
    · exact (N.positiveN z h).le
  let l := fun t : ℝ=>w+t • (v-w)
  by_cases hzero : ∃ t∈Icc (0:ℝ) 1,l t=0
  · obtain ⟨t,ht,he⟩ := hzero
    have hw : w= -t • (v-w) := by unfold l at he;rw [neg_smul];exact eq_neg_of_add_eq_zero_left he
    have hv : v=(1-t) • (v-w) := by
      calc
        v=w+(v-w):=by abel
        _=(-t) • (v-w)+(v-w):=by rw [←hw]
        _=(1-t) • (v-w):=by rw [sub_smul,one_smul,neg_smul];abel
    have hws : ‖w‖=t*‖v-w‖ := by rw [congrArg norm hw,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg ht.1]
    have hvs : ‖v‖=(1-t)*‖v-w‖ := by rw [congrArg norm hv,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    apply abs_le.mpr
    have h1 := hup v
    have h2 := hup w
    rw [hvs] at h1
    rw [hws] at h2
    constructor <;> nlinarith [hnonneg v,hnonneg w,
      mul_nonneg (mul_nonneg hM.le ht.1) (norm_nonneg (v-w)),
      mul_nonneg (mul_nonneg hM.le (sub_nonneg.mpr ht.2)) (norm_nonneg (v-w))]
  · have hD : ∀ t∈Icc (0:ℝ) 1,HasDerivAt (N.N∘l)
        (fderiv ℝ N.N (l t) (v-w)) t := by
      intro t ht
      exact ((hS (l t) (fun h=>hzero ⟨t,ht,h⟩)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
        (by simpa [l] using ((hasDerivAt_id t).smul_const (v-w)).const_add w)
    have hb : ∀ t∈Icc (0:ℝ) 1,‖fderiv ℝ N.N (l t) (v-w)‖≤M*‖v-w‖ := by
      intro t ht
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hnorm _ (fun h=>hzero ⟨t,ht,h⟩)) (norm_nonneg _))
    have h := radialCurveIncrementBound (N.N∘l) _ 0 1 _ (by norm_num) hD hb
    simpa [l,show w+(v-w)=v by abel,Real.norm_eq_abs] using h

end
end HomogeneousRanders
