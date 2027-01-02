import HomogeneousRanders.ActualGlobalScalarGeneral

/-! Joint C1 dependence of the actual time/initial phase map.
Introduce time scaling as a frozen real state in a compactly
supported smooth field. Its fixed-time-1 flow is the original
flow at the scaled time. This yields a true joint derivative,
including the radial time derivative, from the same ODE
initial-value theorem. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set

theorem actualJointTimeInitialContDiffAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    (A : E→E) (hA : ContDiff ℝ ∞ A) (hK : HasCompactSupport A)
    (flow : E→ℝ→E) (h0 : ∀ x,flow x 0=x)
    (hD : ∀ x t,HasDerivAt (flow x) (A (flow x t)) t)
    (τ : ℝ) (x : E) :
    ContDiffAt ℝ 1 (fun p : ℝ×E => flow p.2 p.1) (τ,x) := by
  let b : ContDiffBump τ := ⟨1,2,by norm_num,by norm_num⟩
  let B := fun p : ℝ×E => ((0:ℝ),(b p.1*p.1) • A p.2)
  have hB : ContDiff ℝ ∞ B := by
    unfold B
    exact contDiff_const.prodMk
      (((b.contDiff.comp contDiff_fst).mul contDiff_fst).smul (hA.comp contDiff_snd))
  have hbK : HasCompactSupport B := by
    let S := Metric.closedBall τ 2 ×ˢ tsupport A
    have hS : IsCompact S := (isCompact_closedBall _ _).prod hK
    have hsub : Function.support B⊆S := by
      intro p hp
      constructor
      · by_contra hn
        have he : b p.1=0 := by
          by_contra h
          have hh : p.1 ∈ Function.support b := h
          rw [b.support_eq] at hh
          exact hn (Metric.ball_subset_closedBall hh)
        exact hp (by simp [B,he])
      · by_contra hn
        have he : A p.2=0 := by by_contra h;exact hn (subset_closure (show p.2 ∈ Function.support A from h))
        exact hp (by simp [B,he])
    exact hS.of_isClosed_subset isClosed_closure (closure_minimal hsub hS.isClosed)
  obtain ⟨U,hU0,hUD,hUF⟩ := smoothCompactActualFlowC1 B hB hbK
  obtain ⟨L,hL⟩ := hB.lipschitzWith_of_hasCompactSupport hbK (by simp)
  have he : ∀ p : ℝ×E, dist p.1 τ<1 → U p 1=(p.1,flow p.2 p.1) := by
    intro p hp
    have hb : b p.1=1 := b.one_of_mem_closedBall (Metric.mem_closedBall.mpr hp.le)
    let v := fun t : ℝ => (p.1,flow p.2 (p.1*t))
    have hv : ∀ t,HasDerivAt v (B (v t)) t := by
      intro t
      have h := (hD p.2 (p.1*t)).scomp t ((hasDerivAt_id t).const_mul p.1)
      simpa [B,v,hb] using (hasDerivAt_const t p.1).prodMk h
    have hv0 : v 0=p := by simp [v,h0]
    have hh := globalLipschitzODEUnique B L hL (U p) v (hUD p) hv
      ((hU0 p).trans hv0.symm) 1
    simpa [v] using hh
  have hnear : (fun p : ℝ×E => (U p 1).2)=ᶠ[nhds (τ,x)] (fun p => flow p.2 p.1) := by
    have hnb : ∀ᶠ p : ℝ×E in nhds (τ,x), p.1∈Metric.ball τ 1 :=
      continuous_fst.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
    filter_upwards [hnb] with p hp
    exact congrArg Prod.snd (he p (Metric.mem_ball.mp hp))
  obtain ⟨J,_,_,_,hC⟩ := hUF 1 zero_le_one
  exact (contDiff_snd.comp hC).contDiffAt.congr_of_eventuallyEq hnear.symm

theorem actualJointTimeInitialDerivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    (A : E→E) (hA : ContDiff ℝ ∞ A) (hK : HasCompactSupport A)
    (flow : E→ℝ→E) (h0 : ∀ x,flow x 0=x)
    (hD : ∀ x t,HasDerivAt (flow x) (A (flow x t)) t)
    (hAll : ∀ t,ContDiff ℝ 1 (fun x=>flow x t))
    (τ : ℝ) (x : E) (a : ℝ) (u : E) :
    fderiv ℝ (fun p : ℝ×E => flow p.2 p.1) (τ,x) (a,u)=
      a • A (flow x τ)+fderiv ℝ (fun y=>flow y τ) x u := by
  let V := fun p : ℝ×E => flow p.2 p.1
  have h := (actualJointTimeInitialContDiffAt A hA hK flow h0 hD τ x).differentiableAt (by norm_num)
  have hmap : HasDerivAt (fun t : ℝ => (t,x)) (1,0) τ :=
    (hasDerivAt_id τ).prodMk (hasDerivAt_const τ x)
  have ht := h.hasFDerivAt.comp_hasDerivAt τ hmap
  change HasDerivAt (flow x) _ τ at ht
  have ht := ht.unique (hD x τ)
  have hmap' : HasFDerivAt (fun y : E => (τ,y))
      ((0:E→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ E)) x := by
    simpa using (hasFDerivAt_const τ x).prodMk (hasFDerivAt_id x)
  have hu := congrArg (fun M : E→L[ℝ]E => M u)
    ((h.hasFDerivAt.comp x hmap').unique ((hAll τ).differentiable (by norm_num) x).hasFDerivAt)
  change fderiv ℝ V (τ,x) (1,0)=A (flow x τ) at ht
  change fderiv ℝ V (τ,x) (0,u)=fderiv ℝ (fun y=>flow y τ) x u at hu
  have he : (a,u)=a • ((1:ℝ),(0:E))+(0,u) := by ext <;> simp
  change fderiv ℝ V (τ,x) (a,u)=_
  rw [he,map_add,map_smul,ht,hu]

end
end HomogeneousRanders
