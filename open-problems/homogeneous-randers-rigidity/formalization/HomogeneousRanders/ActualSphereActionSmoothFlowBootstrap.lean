import HomogeneousRanders.ActualSphereActionJetBounds
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
 

/-! Higher regularity of the actual compactly supported
ambient ODE flow. The first variation is the genuine derivative
already constructed in the paper. A compact cutoff of its
prolonged ODE enables induction on regularity without requiring
smoothness of the original spray at zero. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set
universe u

theorem actualCompactFlowDirectionalJointContinuous {E:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    (A:E→E) (hA:ContDiff ℝ ∞ A) (hK:HasCompactSupport A)
    (flow:E→ℝ→E) (h0:∀ x,flow x 0=x) (hD:∀ x t,HasDerivAt (flow x) (A (flow x t)) t)
    (hC:∀ t,ContDiff ℝ 1 (fun x=>flow x t)) (v:E):
    Continuous (fun p:ℝ×E=>(flow p.2 p.1,fderiv ℝ (fun x=>flow x p.1) p.2 v)):=by
  let V:=fun p:ℝ×E=>flow p.2 p.1
  have hV:ContDiff ℝ 1 V:=contDiff_iff_contDiffAt.mpr
    (fun p=>actualJointTimeInitialContDiffAt A hA hK flow h0 hD p.1 p.2)
  have hJ:Continuous (fun p:ℝ×E=>fderiv ℝ V p (0,v)):=
    (hV.continuous_fderiv (by simp)).clm_apply continuous_const
  have he:(fun p:ℝ×E=>fderiv ℝ V p (0,v))=
      (fun p:ℝ×E=>fderiv ℝ (fun x=>flow x p.1) p.2 v):=by
    funext p
    have h:=actualJointTimeInitialDerivative A hA hK flow h0 hD hC p.1 p.2 0 v
    simpa [V] using h
  rw [he] at hJ
  exact hV.continuous.prodMk hJ

theorem actualCompactSmoothFlow_finite {k:ℕ}:
    ∀ {E:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [CompleteSpace E]
      (A:E→E) (_hA:ContDiff ℝ ∞ A) (_hK:HasCompactSupport A)
      (flow:E→ℝ→E) (_h0:∀ x,flow x 0=x) (_hD:∀ x t,HasDerivAt (flow x) (A (flow x t)) t),
      ∀ t,ContDiff ℝ k (fun x=>flow x t):=by
  induction k with
  | zero =>
    intro E _ _ _ _ A hA hK flow h0 hD t
    obtain ⟨U,hU0,hUD,hUF⟩:=smoothCompactActualFlowC1 A hA hK
    obtain ⟨L,hL⟩:=hA.lipschitzWith_of_hasCompactSupport hK (by simp)
    have he:(fun x=>flow x t)=(fun x=>U x t):=funext fun x=>
      globalLipschitzODEUnique A L hL (flow x) (U x) (hD x) (hUD x) ((h0 x).trans (hU0 x).symm) t
    rw [he]
    exact (actualAllTimeInitialDerivative A hA hK U hU0 hUD hUF t).of_le (by simp)
  | succ k ih =>
    intro E _ _ _ _ A hA hK flow h0 hD t
    obtain ⟨U,hU0,hUD,hUF⟩:=smoothCompactActualFlowC1 A hA hK
    obtain ⟨L,hL⟩:=hA.lipschitzWith_of_hasCompactSupport hK (by simp)
    have he:∀ s,(fun x=>flow x s)=(fun x=>U x s):=fun s=>funext fun x=>
      globalLipschitzODEUnique A L hL (flow x) (U x) (hD x) (hUD x) ((h0 x).trans (hU0 x).symm) s
    have hC:∀ s,ContDiff ℝ 1 (fun x=>flow x s):=by
      intro s;rw [he s];exact actualAllTimeInitialDerivative A hA hK U hU0 hUD hUF s
    have hForward:∀ T,0≤T→∃ J:E→ℝ→E→L[ℝ]E,
      (∀ x,J x 0=ContinuousLinearMap.id ℝ E) ∧
      (∀ x s,s∈Icc 0 T→HasDerivAt (J x) ((fderiv ℝ A (flow x s)).comp (J x s)) s) ∧
      (∀ x,HasFDerivAt (fun y=>flow y T) (J x T) x) ∧ ContDiff ℝ 1 (fun x=>flow x T):=by
        intro T hT
        obtain ⟨J,hJ0,hJ,hJD,hJC⟩:=hUF T hT
        refine ⟨J,hJ0,?_,?_,hC T⟩
        · intro x s hs
          have h:=hJ x s hs
          rw [←congrFun (he s) x] at h
          exact h
        · intro x
          rw [he T]
          exact hJD x
    have hstep:ContDiff ℝ ((k:WithTop ℕ∞)+1) (fun x=>flow x t):=by
      apply contDiff_succ_iff_fderiv_apply.mpr
      refine ⟨(hC t).differentiable (by simp),by simp,?_⟩
      intro v
      let J:=fun (x:E) (s:ℝ)=>fderiv ℝ (fun y=>flow y s) x v
      have hJ:=actualGlobalDirectionalVariation A hA hK flow h0 hD hForward
      have hJ0:∀ x,J x 0=v:=fun x=>actualGlobalDirectionalVariationInitial flow h0 x v
      have hJC:Continuous (fun p:ℝ×E=>(flow p.2 p.1,J p.2 p.1)):=
        actualCompactFlowDirectionalJointContinuous A hA hK flow h0 hD hC v
      apply contDiff_iff_contDiffAt.mpr
      intro x0
      let K:=Icc (min 0 t) (max 0 t) ×ˢ Metric.closedBall x0 1
      have hKc:IsCompact K:=isCompact_Icc.prod (isCompact_closedBall _ _)
      let W:=fun p:ℝ×E=>(flow p.2 p.1,J p.2 p.1)
      have hW:Continuous W:=hJC
      obtain ⟨R,hR⟩:=(hKc.image (continuous_norm.comp hW)).bddAbove
      let r:=max R 0+1
      have hr:0<r:=by unfold r;positivity
      let bump:ContDiffBump (0:E×E):=⟨r,r+1,hr,by linarith⟩
      let B:=fun p:E×E=>bump p • (A p.1,fderiv ℝ A p.1 p.2)
      have hB:ContDiff ℝ ∞ B:=by
        unfold B
        exact bump.contDiff.smul ((hA.comp contDiff_fst).prodMk
          (((hA.fderiv_right (by simp)).comp contDiff_fst).clm_apply contDiff_snd))
      have hBK:HasCompactSupport B:=by
        apply (isCompact_closedBall (0:E×E) (r+1)).of_isClosed_subset isClosed_closure
        apply closure_minimal
        · intro p hp
          have hb:bump p≠0:=by intro h;exact hp (by simp [B,h])
          apply Metric.ball_subset_closedBall
          change p ∈ Metric.ball 0 bump.rOut
          rw [←bump.support_eq]
          exact hb
        · exact Metric.isClosed_closedBall
      obtain ⟨Z,hZ0,hZD,hZF⟩:=smoothCompactActualFlowC1 B hB hBK
      obtain ⟨LB,hLB⟩:=hB.lipschitzWith_of_hasCompactSupport hBK (by simp)
      have hZe:∀ x∈Metric.closedBall x0 1,(Z (x,v) t)=(flow x t,J x t):=by
        intro x hx
        let z:=fun s=> (flow x s,J x s)
        have hDz:∀ s∈Icc (min 0 t) (max 0 t),HasDerivAt z (B (z s)) s:=by
          intro s hs
          have hb:‖z s‖≤R:=hR ⟨(s,x),⟨hs,hx⟩,rfl⟩
          have hmem:z s∈Metric.closedBall 0 r:=by
            rw [Metric.mem_closedBall,dist_zero_right]
            exact hb.trans (by unfold r;linarith [le_max_left R 0])
          have hb1:=bump.one_of_mem_closedBall hmem
          unfold B;rw [hb1,one_smul];exact (hD x s).prodMk (hJ x v s)
        have hz0:z 0=(x,v):=by simp [z,h0,hJ0]
        have H0:Z (x,v) 0=z 0:=(hZ0 _).trans hz0.symm
        by_cases ht:0≤t
        · have hDz':∀ s∈Icc 0 t,HasDerivAt z (B (z s)) s:=by simpa [min_eq_left ht,max_eq_right ht] using hDz
          have hu:=ODE_solution_unique_of_mem_Icc_right (v:=fun (_:ℝ)=>B) (s:=fun _=>Set.univ)
            (fun _ _=>hLB.lipschitzOnWith)
            (fun s _=>(hZD (x,v) s).continuousAt.continuousWithinAt)
            (fun s _=>(hZD (x,v) s).hasDerivWithinAt)
            (fun _ _=>mem_univ _)
            (fun s hs=>(hDz' s hs).continuousAt.continuousWithinAt)
            (fun s hs=>(hDz' s ⟨hs.1,hs.2.le⟩).hasDerivWithinAt)
            (fun _ _=>mem_univ _) H0
          exact hu ⟨ht,le_rfl⟩
        · have ht':t≤0:=le_of_not_ge ht
          have hDz':∀ s∈Icc t 0,HasDerivAt z (B (z s)) s:=by simpa [min_eq_right ht',max_eq_left ht'] using hDz
          have hu:=ODE_solution_unique_of_mem_Icc_left (v:=fun (_:ℝ)=>B) (s:=fun _=>Set.univ)
            (fun _ _=>hLB.lipschitzOnWith)
            (fun s _=>(hZD (x,v) s).continuousAt.continuousWithinAt)
            (fun s _=>(hZD (x,v) s).hasDerivWithinAt)
            (fun _ _=>mem_univ _)
            (fun s hs=>(hDz' s hs).continuousAt.continuousWithinAt)
            (fun s hs=>(hDz' s ⟨hs.1.le,hs.2⟩).hasDerivWithinAt)
            (fun _ _=>mem_univ _) H0
          exact hu ⟨le_rfl,ht'⟩
      have hZsmooth:=ih B hB hBK Z hZ0 hZD t
      have hSmooth:ContDiff ℝ k (fun x:E=>(Z (x,v) t).2):=
        contDiff_snd.comp (hZsmooth.comp (contDiff_id.prodMk contDiff_const))
      have hevent:(fun x:E=>(Z (x,v) t).2)=ᶠ[nhds x0](fun x=>J x t):=by
        filter_upwards [Metric.closedBall_mem_nhds x0 (by norm_num:0<(1:ℝ))] with x hx
        exact congrArg Prod.snd (hZe x hx)
      exact hSmooth.contDiffAt.congr_of_eventuallyEq hevent.symm
    simpa [Nat.cast_succ] using hstep

theorem actualCompactSmoothFlow_infty {E:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    (A:E→E) (hA:ContDiff ℝ ∞ A) (hK:HasCompactSupport A)
    (flow:E→ℝ→E) (h0:∀ x,flow x 0=x) (hD:∀ x t,HasDerivAt (flow x) (A (flow x t)) t)
    (t:ℝ):ContDiff ℝ ∞ (fun x=>flow x t):=
  contDiff_infty.mpr fun k=>actualCompactSmoothFlow_finite (k:=k) A hA hK flow h0 hD t

end
end HomogeneousRanders
