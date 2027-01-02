import HomogeneousRanders.AbstractAtlasFlowC1Patching

/-! A local actual variational Picard family confined to a chosen
open set, by shrinking the compact ball in the original C¹ flow
construction. This exposes the actual stay-in-slit condition
needed to identify initial derivatives of atlas geodesics. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem abstractLocalC1ODEFlowInsideOpen [CompleteSpace E] [ProperSpace E]
    (f : E → E) (p : E) (hf : ContDiffAt ℝ 1 f p) (O : Set E) (hO : IsOpen O) (hpO : p∈O) :
    ∃ r > 0, ∃ ε > 0, ∃ flow : E → ℝ → E,
      (∀ x∈Metric.ball p r, flow x 0=x) ∧
      (∀ x∈Metric.ball p r, ∀ t∈Icc (-ε) ε, HasDerivAt (flow x) (f (flow x t)) t) ∧
      (∀ x∈Metric.ball p r,∀ t∈Icc (-ε) ε,flow x t∈O) ∧
      (∀ T∈Icc 0 ε, ∃ J : E → ℝ → E →L[ℝ] E,
        (∀ x∈Metric.ball p r, J x 0=ContinuousLinearMap.id ℝ E) ∧
        (∀ x∈Metric.ball p r, ∀ t∈Icc 0 T,
          HasDerivAt (J x) ((fderiv ℝ f (flow x t)).comp (J x t)) t) ∧
        (∀ x∈Metric.ball p r, HasFDerivAt (fun y => flow y T) (J x T) x) ∧
        ContDiffOn ℝ 1 (fun x => flow x T) (Metric.ball p r)) := by
  obtain ⟨V,hVo,hpV,hV⟩ := hf.contDiffOn' le_rfl (by simp)
  simp only [Set.insert_eq_of_mem (Set.mem_univ p),Set.univ_inter] at hV
  obtain ⟨R,hR,hRV⟩ := Metric.mem_nhds_iff.mp ((hVo.inter hO).mem_nhds ⟨hpV,hpO⟩)
  let S := Metric.closedBall p (R/2)
  have hSV : S⊆V := by
    intro y hy
    refine (hRV (a:=y) ?_).1
    have hy' : dist y p≤R/2 := Metric.mem_closedBall.mp hy
    exact Metric.mem_ball.mpr (by linarith)
  have hSc : IsCompact S := isCompact_closedBall _ _
  have hSconv : Convex ℝ S := convex_closedBall _ _
  have hSd : ∀ y∈S, DifferentiableAt ℝ f y :=
    fun y hy => (hV y (hSV hy)).contDiffAt (hVo.mem_nhds (hSV hy)) |>.differentiableAt_one
  have hSf : ContinuousOn (fderiv ℝ f) S :=
    (hV.continuousOn_fderiv_of_isOpen hVo le_rfl).mono hSV
  obtain ⟨a,ha,b,r,L,K,hr,hpl⟩ := IsPicardLindelof.of_contDiffAt_one hf 0
  obtain ⟨Φ,hΦ,hΦc⟩ := hpl.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  have hpR : p∈Metric.closedBall p (r:ℝ) := Metric.mem_closedBall_self r.2
  have hΦ0 : Φ (p,0)=p := (hΦ p hpR).1
  have hD : Metric.closedBall p (r:ℝ) ×ˢ Icc (0-a) (0+a) ∈ nhds (p,(0:ℝ)) :=
    prod_mem_nhds (Metric.closedBall_mem_nhds _ hr')
      (Icc_mem_nhds (by linarith) (by linarith))
  have hΦat : ContinuousAt Φ (p,0) :=
    (hΦc (p,0) ⟨hpR,by constructor <;> linarith⟩).continuousAt hD
  obtain ⟨d,hd,hd'⟩ := Metric.continuousAt_iff.mp hΦat (R/2) (by positivity)
  let ρ := min ((r:ℝ)/2) (d/2)
  let ε := min (a/2) (d/2)
  have hρ : 0<ρ := lt_min (by positivity) (by positivity)
  have hε : 0<ε := lt_min (by positivity) (by positivity)
  have hρr : ρ<(r:ℝ) := (min_le_left _ _).trans_lt (by linarith)
  have hερ : ε<a := (min_le_left _ _).trans_lt (by linarith)
  have hρd : ρ<d := (min_le_right _ _).trans_lt (by linarith)
  have hεd : ε<d := (min_le_right _ _).trans_lt (by linarith)
  let flow := fun (x : E) (t : ℝ) => Φ (x,t)
  have hxR : ∀ x∈Metric.ball p ρ, x∈Metric.closedBall p (r:ℝ) :=
    fun x hx => Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hx).trans hρr).le
  have h0 : ∀ x∈Metric.ball p ρ, flow x 0=x := fun x hx => (hΦ x (hxR x hx)).1
  have hODE : ∀ x∈Metric.ball p ρ, ∀ t∈Icc (-ε) ε,
      HasDerivAt (flow x) (f (flow x t)) t := by
    intro x hx t ht
    have h1 : 0-a<t := by linarith [ht.1]
    have h2 : t<0+a := by linarith [ht.2]
    exact ((hΦ x (hxR x hx)).2 t ⟨h1.le,h2.le⟩).hasDerivAt (Icc_mem_nhds h1 h2)
  have hStay : ∀ x∈Metric.ball p ρ, ∀ t∈Icc (-ε) ε, flow x t∈S := by
    intro x hx t ht
    have hdist : dist (x,t) (p,(0:ℝ))<d := by
      rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero]
      exact ⟨(Metric.mem_ball.mp hx).trans hρd,(abs_le.mpr ht).trans_lt hεd⟩
    have h := hd' hdist
    rw [hΦ0] at h
    exact Metric.mem_closedBall.mpr h.le
  have hSO : S⊆O := by
    intro y hy
    have hy' : dist y p≤R/2 := Metric.mem_closedBall.mp hy
    exact (hRV (Metric.mem_ball.mpr (by linarith))).2
  refine ⟨ρ,hρ,ε,hε,flow,h0,hODE,fun x hx t ht=>hSO (hStay x hx t ht),?_⟩
  intro T hT
  have hsub : Icc 0 T⊆Icc (-ε) ε := fun t ht =>
    ⟨by linarith [ht.1],ht.2.trans hT.2⟩
  exact actualODEFlowC1 f S hSc hSconv hSd hSf flow (Metric.ball p ρ)
    Metric.isOpen_ball T hT.1 h0
    (fun x hx t ht => hODE x hx t (hsub ht))
    (fun x hx t ht => hStay x hx t (hsub ht))

end
end HomogeneousRanders
