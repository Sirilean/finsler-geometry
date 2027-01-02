import HomogeneousRanders.ActualSmoothAmbientFlowFamily

/-! The first variation is the actual derivative of the original
smooth ambient initial-value flow. Backward time is handled by
the reversed vector field, and the genuine flow group law
allows differentiability of the linearized flow at every real
time, including zero, without a one-sided derivative gap. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set

theorem actualAutonomousGlobalFlowLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E→E) (L : NNReal) (hL : LipschitzWith L A)
    (flow : E→ℝ→E) (h0 : ∀ x,flow x 0=x)
    (hD : ∀ x t, HasDerivAt (flow x) (A (flow x t)) t)
    (x : E) (s t : ℝ) : flow x (s+t)=flow (flow x s) t := by
  let u := fun t => flow x (s+t)
  have hu : ∀ t, HasDerivAt u (A (u t)) t := by
    intro t
    simpa [u] using (hD x (s+t)).scomp t ((hasDerivAt_id t).const_add s) 
  have hzero : u 0=flow (flow x s) 0 := by simp [u,h0]
  exact globalLipschitzODEUnique A L hL u (flow (flow x s)) hu (hD _) hzero t

theorem actualAllTimeInitialDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    (A : E→E) (hA : ContDiff ℝ ∞ A) (hK : HasCompactSupport A)
    (flow : E→ℝ→E) (h0 : ∀ x,flow x 0=x)
    (hD : ∀ x t, HasDerivAt (flow x) (A (flow x t)) t)
    (hForward : ∀ T, 0≤T → ∃ J : E→ℝ→E→L[ℝ]E,
        (∀ x,J x 0=ContinuousLinearMap.id ℝ E) ∧
        (∀ x t,t∈Icc 0 T → HasDerivAt (J x) ((fderiv ℝ A (flow x t)).comp (J x t)) t) ∧
        (∀ x,HasFDerivAt (fun y=>flow y T) (J x T) x) ∧ ContDiff ℝ 1 (fun x=>flow x T)) :
    ∀ t, ContDiff ℝ 1 (fun x=>flow x t) := by
  intro t
  by_cases ht : 0≤t
  · obtain ⟨J,_,_,_,h⟩ := hForward t ht
    exact h
  · obtain ⟨rev,hrev0,hrevD,hrevF⟩ := smoothCompactActualFlowC1
      (fun x => -A x) hA.neg hK.neg
    obtain ⟨L,hL⟩ := hA.lipschitzWith_of_hasCompactSupport hK (by simp)
    have hLn : LipschitzWith L (fun x => -A x) := hL.neg
    have he : ∀ x s, rev x s=flow x (-s) := by
      intro x s
      have hD' : ∀ r, HasDerivAt (fun r=>flow x (-r)) (-A (flow x (-r))) r := by
        intro r
        simpa using (hD x (-r)).scomp r (hasDerivAt_id r).neg
      exact globalLipschitzODEUnique (fun y=>-A y) L hLn (rev x) (fun r=>flow x (-r))
        (hrevD x) hD' (by simp [hrev0,h0]) s
    obtain ⟨J,_,_,_,hc⟩ := hrevF (-t) (by linarith)
    have hEq : (fun x=>rev x (-t))=(fun x=>flow x t) := funext (fun x=>by rw [he,neg_neg])
    rwa [hEq] at hc

theorem actualForwardVariationalDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E→E) (hA : ContDiff ℝ ∞ A) (flow : E→ℝ→E) (h0 : ∀ x,flow x 0=x)
    (hD : ∀ x t,HasDerivAt (flow x) (A (flow x t)) t)
    (hForward : ∀ T, 0≤T → ∃ J : E→ℝ→E→L[ℝ]E,
      (∀ x,J x 0=ContinuousLinearMap.id ℝ E) ∧
      (∀ x t,t∈Icc 0 T → HasDerivAt (J x) ((fderiv ℝ A (flow x t)).comp (J x t)) t) ∧
      (∀ x,HasFDerivAt (fun y=>flow y T) (J x T) x) ∧ ContDiff ℝ 1 (fun x=>flow x T))
    (x : E) (T : ℝ) (hT : 0<T) :
    HasDerivAt (fun t => fderiv ℝ (fun y=>flow y t) x)
      ((fderiv ℝ A (flow x T)).comp (fderiv ℝ (fun y=>flow y T) x)) T := by
  obtain ⟨J,hJ0,hJ,hJD,hJC⟩ := hForward (T+1) (by linarith)
  -- Uniqueness of the linear variational equations on overlapping
  have hInitial : flow x 0=x := h0 x
  -- forward windows identifies the same derivative at every t in the window.
  have hJactual : ∀ t∈Ioo 0 (T+1), J x t=fderiv ℝ (fun y=>flow y t) x := by
    intro t ht
    obtain ⟨V,hV0,hV,hVD,hVC⟩ := hForward t ht.1.le
    let C := fun s => fderiv ℝ A (flow x s)
    -- On the closed short window both solve the identical linear IVP.
    have hcc : Continuous C := (hA.continuous_fderiv (by simp)).comp
      (continuous_iff_continuousAt.mpr (fun s => (hD x s).continuousAt))
    obtain ⟨K,hK⟩ := (isCompact_Icc.image_of_continuousOn
      (continuous_norm.comp_continuousOn hcc.continuousOn)).bddAbove
    let M := max K 1
    have hM : 0<M := zero_lt_one.trans_le (le_max_right _ _)
    have hMb : ∀ s∈Icc (0:ℝ) t, ‖C s‖≤M :=
      fun s hs => (hK ⟨s,hs,rfl⟩).trans (le_max_left _ _)
    have hh := actualODEVariationalSeparation C C M t 0 hM le_rfl
      hMb hMb (fun s hs => by simp) (J x) (V x) (hJ0 x) (hV0 x)
      (fun s hs => hJ x s ⟨hs.1,hs.2.trans ht.2.le⟩) (hV x) t (right_mem_Icc.mpr ht.1.le)
    have hz : ‖J x t-V x t‖=0 := le_antisymm (by simpa using hh) (norm_nonneg _)
    have he : J x t=V x t := sub_eq_zero.mp (norm_eq_zero.mp hz)
    rw [he,(hVD x).fderiv]
  have hnear : J x =ᶠ[nhds T] (fun t=>fderiv ℝ (fun y=>flow y t) x) := by
    filter_upwards [Ioo_mem_nhds hT (by linarith : T<T+1)] with t ht
    exact hJactual t ht
  have hd := (hJ x T ⟨hT.le,by linarith⟩).congr_of_eventuallyEq hnear.symm
  rwa [hJactual T ⟨hT,by linarith⟩] at hd

end
end HomogeneousRanders

namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set

theorem actualGlobalDirectionalVariation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    (A : E→E) (hA : ContDiff ℝ ∞ A) (hK : HasCompactSupport A)
    (flow : E→ℝ→E) (h0 : ∀ x,flow x 0=x)
    (hD : ∀ x t,HasDerivAt (flow x) (A (flow x t)) t)
    (hForward : ∀ T, 0≤T → ∃ J : E→ℝ→E→L[ℝ]E,
      (∀ x,J x 0=ContinuousLinearMap.id ℝ E) ∧
      (∀ x t,t∈Icc 0 T → HasDerivAt (J x) ((fderiv ℝ A (flow x t)).comp (J x t)) t) ∧
      (∀ x,HasFDerivAt (fun y=>flow y T) (J x T) x) ∧ ContDiff ℝ 1 (fun x=>flow x T))
    (x u : E) (t : ℝ) :
    let J := fun t=>fderiv ℝ (fun y=>flow y t) x u
    HasDerivAt J (fderiv ℝ A (flow x t) (J t)) t := by
  obtain ⟨L,hL⟩ := hA.lipschitzWith_of_hasCompactSupport hK (by simp)
  have hAll := actualAllTimeInitialDerivative A hA hK flow h0 hD hForward
  let s := t-1
  let y := flow x s
  let w := fderiv ℝ (fun z=>flow z s) x u
  let P := fun r=>fderiv ℝ (fun z=>flow z r) y w
  have hP := (actualForwardVariationalDerivative A hA flow h0 hD hForward y 1 (by norm_num)).clm_apply
    (hasDerivAt_const (1:ℝ) w)
  have hP' : HasDerivAt P (fderiv ℝ A (flow y 1) (P 1)) 1 := by
    simpa [P] using hP
  have he : ∀ r, fderiv ℝ (fun z=>flow z r) x u=P (r-s) := by
    intro r
    have hEq : (fun z=>flow z r)=(fun z=>flow (flow z s) (r-s)) := by
      funext z
      have h := actualAutonomousGlobalFlowLaw A L hL flow h0 hD z s (r-s)
      rwa [show s+(r-s)=r by ring] at h
    have h1 := ((hAll s).differentiable (by norm_num) x).hasFDerivAt
    have h2 := ((hAll (r-s)).differentiable (by norm_num) y).hasFDerivAt.comp x h1
    unfold Function.comp at h2
    rw [←hEq] at h2
    rw [h2.fderiv]
    rfl
  have hyt : flow y 1=flow x t := by
    rw [←actualAutonomousGlobalFlowLaw A L hL flow h0 hD x s 1]
    congr 1
    unfold s;ring
  have hts : t-s=1 := by unfold s;ring
  have hline : HasDerivAt (fun r=>r-s) 1 t := (hasDerivAt_id t).sub_const s
  rw [←hts] at hP'
  have h := hP'.scomp t hline
  have hEq : (fun r=>P (r-s))=(fun r=>fderiv ℝ (fun y=>flow y r) x u) := funext
    (fun r=>(he r).symm)
  unfold Function.comp at h
  rw [hEq,hts,hyt] at h
  rw [show P 1=fderiv ℝ (fun y=>flow y t) x u by rw [←hts];exact (he t).symm] at h
  simpa using h

theorem actualGlobalDirectionalVariationInitial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (flow : E→ℝ→E) (h0 : ∀ x,flow x 0=x) (x u : E) :
    fderiv ℝ (fun y=>flow y 0) x u=u := by
  rw [show (fun y=>flow y 0)=id from funext h0,fderiv_id]
  rfl

theorem actualGlobalDirectionalVariationSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E→E) (hA : ContDiff ℝ ∞ A) (v J : ℝ→E)
    (hv : ContDiff ℝ ∞ v) (hJ : ∀ t,HasDerivAt J (fderiv ℝ A (v t) (J t)) t) :
    ContDiff ℝ ∞ J := by
  have hdiff : Differentiable ℝ J := fun t=>(hJ t).differentiableAt
  have hfinite : ∀ m : ℕ, ContDiff ℝ m J := by
    intro m
    induction m with
    | zero => simpa using hdiff.continuous
    | succ m ih =>
      have hB : ContDiff ℝ m (fun t=> fderiv ℝ A (v t)) :=
        (contDiff_infty.mp (show ContDiff ℝ ∞ (fderiv ℝ A) from hA.fderiv_right (by simp)) m).comp (contDiff_infty.mp hv m)
      have hD := hB.clm_apply ih
      have he : deriv J=(fun t=> fderiv ℝ A (v t) (J t)) := funext (fun t=>(hJ t).deriv)
      exact contDiff_succ_iff_deriv.mpr ⟨hdiff,by simp,he.symm ▸ hD⟩
  exact contDiff_infty.mpr hfinite

end
end HomogeneousRanders
