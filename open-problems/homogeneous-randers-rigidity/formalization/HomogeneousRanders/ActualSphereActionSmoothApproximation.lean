import HomogeneousRanders.ActualSphereActionActualHomogeneousSpace
import HomogeneousRanders.ActualSmoothCompactExtension

/-! Uniform smooth ambient approximation of a continuous
map on an arbitrary compact subset of a finite-dimensional
real space. A genuine finite smooth bump partition gives
the approximation, with no assumption that the original
continuous map extends smoothly. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators
open Filter Topology Set

theorem actualCompactContinuousSmoothApproximation
    {E G:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (K:Set E) (hK:IsCompact K) (f:K→G) (hf:Continuous f)
    (ε:ℝ) (hε:0<ε):
    ∃ A:E→G,ContDiff ℝ ∞ A ∧ ∀ x:K,‖A x.val-f x‖<ε:=by
  classical
  have hballs:∀ x:K,∃ r:ℝ,0<r ∧ ∀ y:K,dist y.val x.val<2*r→‖f y-f x‖<ε/2:=by
    intro x
    obtain ⟨s,hs,hsub⟩:=Metric.continuousAt_iff.mp (hf.continuousAt (x:=x)) (ε/2) (by positivity)
    refine ⟨s/3,by positivity,?_⟩
    intro y hy
    have H:=hsub (x:=y) (lt_trans hy (by linarith))
    simpa only [dist_eq_norm] using H
  choose r hr hlocal using hballs
  let B:=fun x:K=>Metric.ball x.val (r x)
  have hcover:K⊆⋃ x:K,B x:=by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,Metric.mem_ball_self (hr _)⟩
  obtain ⟨s,hs⟩:=hK.elim_finite_subcover B (fun _=>Metric.isOpen_ball) hcover
  let b:=fun x:K=>(⟨r x,2*r x,hr x,by linarith [hr x]⟩:ContDiffBump x.val)
  let W:=fun y:E=>∑ x∈s,b x y
  let G0:=fun y:E=>∑ x∈s,b x y • f x
  have hW:ContDiff ℝ ∞ W:=ContDiff.sum (fun x _=>(b x).contDiff)
  have hG:ContDiff ℝ ∞ G0:=ContDiff.sum (fun x _=>(b x).contDiff.smul contDiff_const)
  have hWn:∀ y,0≤W y:=fun y=>Finset.sum_nonneg (fun x _=>(b x).nonneg)
  have hW1:∀ y∈K,1≤W y:=by
    intro y hy
    obtain ⟨x,hx,hyx⟩:=mem_iUnion₂.mp (hs hy)
    have hby:b x y=1:=(b x).one_of_mem_closedBall (Metric.ball_subset_closedBall hyx)
    rw [←hby]
    exact Finset.single_le_sum (fun i _=>(b i).nonneg) hx
  let D:=fun y=>W y+(1-Real.smoothTransition (W y))
  have hDc:ContDiff ℝ ∞ D:=hW.add (contDiff_const.sub (Real.smoothTransition.contDiff.comp hW))
  have hD:∀ y,0<D y:=by
    intro y
    rcases eq_or_lt_of_le (hWn y) with h|h
    · simp [D,←h,Real.smoothTransition.zero_of_nonpos]
    · have h1:=Real.smoothTransition.le_one (W y)
      unfold D
      linarith
  let A:=fun y=>(D y)⁻¹ • G0 y
  have hA:ContDiff ℝ ∞ A:=(hDc.inv (fun y=>ne_of_gt (hD y))).smul hG
  refine ⟨A,hA,?_⟩
  intro y
  have hD1:D y.val=W y.val:=by
    unfold D
    rw [Real.smoothTransition.one_of_one_le (hW1 y.val y.property)]
    ring
  have hWp:0<W y.val:=lt_of_lt_of_le zero_lt_one (hW1 y.val y.property)
  have he:A y.val-f y=(W y.val)⁻¹ • ∑ x∈s,b x y.val • (f x-f y):=by
    have hsum:(∑ x∈s,b x y.val • (f x-f y))=G0 y.val-W y.val • f y:=by
      unfold G0 W
      simp only [smul_sub,Finset.sum_sub_distrib,Finset.sum_smul]
    unfold A
    rw [hD1,hsum,smul_sub,smul_smul,inv_mul_cancel₀ hWp.ne',one_smul]
  have hbnd:∀ x∈s,‖b x y.val • (f x-f y)‖≤b x y.val*(ε/2):=by
    intro x hx
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (b x).nonneg]
    by_cases hb:b x y.val=0
    · simp [hb]
    · have hh:y.val∈Metric.ball x.val (b x).rOut:=by
        rw [←(b x).support_eq]
        exact hb
      have hxy:=hlocal x y (Metric.mem_ball.mp hh)
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_left (le_of_lt hxy) (b x).nonneg
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (le_of_lt hWp))]
  calc
    _≤(W y.val)⁻¹ * ∑ x∈s,‖b x y.val • (f x-f y)‖:=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (le_of_lt hWp))
    _≤(W y.val)⁻¹ * ∑ x∈s,b x y.val*(ε/2):=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbnd) (inv_nonneg.mpr (le_of_lt hWp))
    _=ε/2:=by rw [←Finset.sum_mul,←show W y.val=∑ x∈s,b x y.val from rfl,←mul_assoc,inv_mul_cancel₀ hWp.ne',one_mul]
    _<ε:=by linarith

end
end HomogeneousRanders
