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

theorem abstractLocalC1ODEFlowInsideOpenUniformVariation [CompleteSpace E] [ProperSpace E]
    (f : E → E) (p : E) (hf : ContDiffAt ℝ 1 f p) (O : Set E) (hO : IsOpen O) (hpO : p∈O) :
    ∃ r > 0, ∃ ε > 0, ∃ flow : E → ℝ → E,
      (∀ x∈Metric.ball p r, flow x 0=x) ∧
      (∀ x∈Metric.ball p r, ∀ t∈Icc (-ε) ε, HasDerivAt (flow x) (f (flow x t)) t) ∧
      (∀ x∈Metric.ball p r,∀ t∈Icc (-ε) ε,flow x t∈O) ∧
      (∀ x∈Metric.ball p r,∃ J : ℝ→E→L[ℝ]E,
        J 0=ContinuousLinearMap.id ℝ E ∧
        (∀ t∈Ioo (-ε) ε,HasDerivAt J ((fderiv ℝ f (flow x t)).comp (J t)) t) ∧
        (∀ t∈Ioo (-ε) ε,HasFDerivAt (fun y=>flow y t) (J t) x)) := by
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
  intro x hx
  let a := fun t=>fderiv ℝ f (flow x t)
  have hAc : ContinuousOn a (Icc 0 ε) :=
    hSf.comp (fun t ht=>(hODE x hx t ⟨by linarith [ht.1],ht.2⟩).continuousAt.continuousWithinAt)
      (fun t ht=>hStay x hx t ⟨by linarith [ht.1],ht.2⟩)
  let b : ℝ→E→L[ℝ]E := fun t=> -a (-t)
  have hBc : ContinuousOn b (Icc 0 ε) := by
    apply ContinuousOn.neg
    exact hSf.comp (fun t ht=>((hODE x hx (-t)
      ⟨by linarith [ht.2],by linarith [ht.1]⟩).continuousAt.comp continuous_neg.continuousAt).continuousWithinAt)
      (fun t ht=>hStay x hx (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩)
  obtain ⟨P,hP0,hP⟩ := actualODEVariationalExistsOnClosed a ε hε.le hAc
  obtain ⟨Q,hQ0,hQ⟩ := actualODEVariationalExistsOnClosed b ε hε.le hBc
  let J : ℝ→E→L[ℝ]E := fun t=>if 0≤t then P t else Q (-t)
  have hJ0 : J 0=ContinuousLinearMap.id ℝ E := by simp [J,hP0]
  have hJpos : ∀ t∈Icc 0 ε,J t=P t := fun t ht=>if_pos ht.1
  have hJneg : ∀ t∈Icc (-ε) 0,J t=Q (-t) := by
    intro t ht
    by_cases h : 0≤t
    · have hzero : t=0 := le_antisymm ht.2 h
      simp [J,hzero,hP0,hQ0]
    · simp [J,h]
  have hnegD : ∀ t∈Icc (-ε) 0,
      HasDerivAt (fun s=>Q (-s)) ((a t).comp (Q (-t))) t := by
    intro t ht
    have hd := (hQ (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩).scomp t ((hasDerivAt_id t).neg)
    simpa [b,ContinuousLinearMap.neg_comp,neg_neg] using hd
  refine ⟨J,hJ0,?_,?_⟩
  · intro t ht
    by_cases hp : 0<t
    · have hnear : J=ᶠ[nhds t] P := by
        filter_upwards [Ioi_mem_nhds hp] with s hs
        exact if_pos hs.le
      exact ((hP t ⟨hp.le,ht.2.le⟩).congr_of_eventuallyEq hnear).congr_deriv
        (by rw [hJpos t ⟨hp.le,ht.2.le⟩])
    · by_cases hn : t<0
      · have hnear : J=ᶠ[nhds t] (fun s=>Q (-s)) := by
          filter_upwards [Iio_mem_nhds hn] with s hs
          exact if_neg (not_le.mpr hs)
        exact ((hnegD t ⟨ht.1.le,hn.le⟩).congr_of_eventuallyEq hnear).congr_deriv
          (by rw [hJneg t ⟨ht.1.le,hn.le⟩])
      · have hzero : t=0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
        subst t
        have hdp := (hP 0 ⟨le_rfl,hε.le⟩).hasDerivWithinAt (s:=Icc 0 ε)
        have hdn := (hnegD 0 ⟨by linarith,le_rfl⟩).hasDerivWithinAt (s:=Icc (-ε) 0)
        rw [hP0] at hdp
        rw [neg_zero,hQ0] at hdn
        have hp' : HasDerivWithinAt J ((a 0).comp (ContinuousLinearMap.id ℝ E)) (Icc 0 ε) 0 :=
          hdp.congr hJpos (hJpos 0 ⟨le_rfl,hε.le⟩)
        have hn' : HasDerivWithinAt J ((a 0).comp (ContinuousLinearMap.id ℝ E)) (Icc (-ε) 0) 0 :=
          hdn.congr hJneg (hJneg 0 ⟨by linarith,le_rfl⟩)
        have hU : Icc 0 ε ∪ Icc (-ε) 0=Icc (-ε) ε := by
          ext s; simp only [mem_union,mem_Icc]; constructor <;> intro hs
          · rcases hs with hs|hs <;> constructor <;> linarith
          · by_cases h : 0≤s
            · exact Or.inl ⟨h,hs.2⟩
            · exact Or.inr ⟨hs.1,le_of_not_ge h⟩
        rw [hJ0]
        exact ((hp'.union hn').mono (by rw [hU])).hasDerivAt (Icc_mem_nhds (by linarith) hε)
  · intro t ht
    obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hx)
    by_cases hp : 0≤t
    · rw [hJpos t ⟨hp,ht.2.le⟩]
      exact actualODEFlowHasFDerivAt f S hSc hSconv hSd hSf flow x δ t hδ hp
        (fun y hy=>h0 y (hsub hy))
        (fun y hy s hs=>hODE y (hsub hy) s ⟨by linarith [hs.1],hs.2.trans ht.2.le⟩)
        (fun y hy s hs=>hStay y (hsub hy) s ⟨by linarith [hs.1],hs.2.trans ht.2.le⟩)
        P hP0 (fun s hs=>hP s ⟨hs.1,hs.2.trans ht.2.le⟩)
    · have hn : 0≤ -t := by linarith
      have hdf : ∀ y∈S,DifferentiableAt ℝ (fun z=> -f z) y := fun y hy=>(hSd y hy).neg
      have hdfEq : ∀ y∈S,fderiv ℝ (fun z=> -f z) y= -fderiv ℝ f y :=
        fun y hy=>((hSd y hy).hasFDerivAt.neg).fderiv
      have hfc : ContinuousOn (fderiv ℝ (fun z=> -f z)) S :=
        hSf.neg.congr (fun y hy=>hdfEq y hy)
      let H := fun y s=>flow y (-s)
      have hStayH : ∀ y∈Metric.ball x δ,∀ s∈Icc 0 (-t),H y s∈S := by
        intro y hy s hs
        exact hStay y (hsub hy) (-s) ⟨by linarith [hs.2,ht.1],by linarith [hs.1]⟩
      have hODEH : ∀ y∈Metric.ball x δ,∀ s∈Icc 0 (-t),
          HasDerivAt (H y) (-f (H y s)) s := by
        intro y hy s hs
        have hd := (hODE y (hsub hy) (-s) ⟨by linarith [hs.2,ht.1],by linarith [hs.1]⟩).scomp s
          ((hasDerivAt_id s).neg)
        simpa [H] using hd
      have hQ' : ∀ s∈Icc 0 (-t),HasDerivAt Q
          ((fderiv ℝ (fun z=> -f z) (H x s)).comp (Q s)) s := by
        intro s hs
        rw [hdfEq _ (hStayH x (Metric.mem_ball_self hδ) s hs)]
        exact hQ s ⟨hs.1,by linarith [hs.2,ht.1]⟩
      have h := actualODEFlowHasFDerivAt (fun z=> -f z) S hSc hSconv hdf hfc H x δ (-t) hδ hn
        (fun y hy=>by simpa [H] using h0 y (hsub hy)) hODEH hStayH Q hQ0 hQ'
      rw [hJneg t ⟨ht.1.le,(le_of_not_ge hp)⟩]
      simpa [H] using h

end
end HomogeneousRanders
