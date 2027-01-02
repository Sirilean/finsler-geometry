import HomogeneousRanders.ActualExpLiftCovering
import HomogeneousRanders.ActualLiftDifferentiability
import HomogeneousRanders.ActualBoundaryZeroExponential

/-! The actual nonreversible forward length inequality bounds the
radius of *any* partial lift of a differentiable path. A lift may
pass through the origin; the scalar bound uses the last zero
before its endpoint, not a false assumption of differentiability
at the zero tangent vector. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology

/-- One-sided scalar growth on intervals where a nonnegative
radius is positive. No differentiability at a zero is required. -/
theorem actualPositiveRadiusGrowth (r : ℝ→ℝ) (T M : ℝ) (hT : 0≤T) (hM : 0≤M)
    (hc : ContinuousOn r (Icc 0 T)) (hN : ∀ t∈Icc 0 T,0≤r t)
    (hd : ∀ t∈Ioo 0 T,0<r t→DifferentiableAt ℝ r t ∧ deriv r t≤M) :
    r T≤r 0+M*T := by
  by_cases hT0 : T=0
  · simp [hT0]
  have hTp : 0<T := lt_of_le_of_ne hT (Ne.symm hT0)
  by_cases hzero : r T=0
  · rw [hzero]
    exact add_nonneg (hN 0 ⟨le_rfl,hT⟩) (mul_nonneg hM hT)
  have hTpR : 0<r T := lt_of_le_of_ne (hN T ⟨hT,le_rfl⟩) (Ne.symm hzero)
  let R := fun t => r (max 0 (min t T))
  have hR : Continuous R := hc.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
    (fun t => ⟨le_max_left _ _,max_le hT (min_le_right _ _)⟩)
  have hRE (t : ℝ) (ht : t∈Icc 0 T) : R t=r t := by
    dsimp [R];rw [min_eq_left ht.2,max_eq_right ht.1]
  let Z : Set ℝ := Icc 0 T ∩ R ⁻¹' {0}
  have hZ : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.inter (isClosed_singleton.preimage hR)) inter_subset_left
  have haChoice : ∃ a∈Icc (0:ℝ) T,a<T ∧ r a≤r 0 ∧
      ∀ t∈Ioc a T,0<r t := by
    by_cases hne : Z.Nonempty
    · obtain ⟨a,ha,hmax⟩ := hZ.exists_isMaxOn hne continuous_id.continuousOn
      have ha0 : r a=0 := by
        have hh : R a=0 := ha.2
        rwa [hRE a ha.1] at hh
      have haT : a<T := by
        apply lt_of_le_of_ne ha.1.2
        intro h
        exact hzero (h ▸ ha0)
      refine ⟨a,ha.1,haT,by rw [ha0];exact hN 0 ⟨le_rfl,hT⟩,?_⟩
      intro t ht
      have htI : t∈Icc (0:ℝ) T := ⟨ha.1.1.trans ht.1.le,ht.2⟩
      apply lt_of_le_of_ne (hN t htI)
      intro h
      have htZ : t∈Z := ⟨htI,by change R t=0;rw [hRE t htI,←h]⟩
      exact (not_le_of_gt ht.1) (hmax htZ)
    · refine ⟨0,⟨le_rfl,hT⟩,hTp,le_rfl,?_⟩
      intro t ht
      have htI : t∈Icc (0:ℝ) T := ⟨ht.1.le,ht.2⟩
      apply lt_of_le_of_ne (hN t htI)
      intro h
      exact hne ⟨t,htI,by change R t=0;rw [hRE t htI,←h]⟩
  obtain ⟨a,ha,haT,hra,hpos⟩ := haChoice
  have hbound (s : ℝ) (hs : s∈Ioo a T) : r T≤r s+M*(T-s) := by
    let B := fun t=>r s+M*(t-s)
    have hcs : ContinuousOn r (Icc s T) := hc.mono (fun t ht=>⟨ha.1.trans (hs.1.le.trans ht.1),ht.2⟩)
    have hh (t : ℝ) (ht : t∈Ico s T) : DifferentiableAt ℝ r t ∧ deriv r t≤M :=
      hd t ⟨ha.1.trans_lt (hs.1.trans_le ht.1),ht.2⟩ (hpos t ⟨hs.1.trans_le ht.1,ht.2.le⟩)
    have hBC : Continuous B := by unfold B;fun_prop
    have hBD (t : ℝ) : HasDerivAt B M t := by
      unfold B
      simpa using (((hasDerivAt_id t).sub_const s).const_mul M).const_add (r s)
    have h := image_le_of_deriv_right_le_deriv_boundary hcs
      (fun t ht => (hh t ht).1.hasDerivAt.hasDerivWithinAt)
      (B:=B) (B':=fun _=>M) (by simp [B]) hBC.continuousOn
      (fun t _ => (hBD t).hasDerivWithinAt) (fun t ht=>(hh t ht).2)
    exact h ⟨hs.2.le,le_rfl⟩
  have hlim : r T≤r a+M*(T-a) := by
    by_contra! H
    let g := fun t=>r t+M*(T-t)
    have hg : ContinuousWithinAt g (Icc 0 T) a :=
      (hc a ha).add ((continuous_const.mul (continuous_const.sub continuous_id)).continuousWithinAt)
    have he : ∀ᶠ t in nhdsWithin a (Icc (0:ℝ) T),g t<r T :=
      hg.eventually (gt_mem_nhds H)
    obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhdsWithin_iff.mp he
    let s := a+min (δ/2) ((T-a)/2)
    have hstep : 0<min (δ/2) ((T-a)/2) := lt_min (by positivity) (by linarith)
    have hs : s∈Ioo a T := ⟨by dsimp [s];linarith,
      by dsimp [s];linarith [min_le_right (δ/2) ((T-a)/2)]⟩
    have hsball : s∈Metric.ball a δ := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hs.1)]
      dsimp [s]
      linarith [min_le_left (δ/2) ((T-a)/2)]
    have hh' := hh ⟨hsball,⟨ha.1.trans hs.1.le,hs.2.le⟩⟩
    exact (not_lt_of_ge (hbound s hs)) hh'
  exact hlim.trans (by nlinarith [mul_nonneg hM ha.1])

/-- Exact compact bound for all partial lifts of an actual path
when no positive conjugate time is present. The parameter M is
a bound on the actual forward F-speed (not on an auxiliary
reversible length). -/
theorem actualNoConjugatePartialLiftBound {n : ℕ} (hn : 1≤n)
    {F : SphereMetric (Fin (n+1))} {hAtlas : HasAtlas (ι:=Fin (n+1)) n}
    (P : ActualUnitFlowFamily F hAtlas) (x : Vec (Fin (n+1))) (hx : OnSphere x)
    (hNC : ∀ v : collapseTangentSubmodule x, v.val≠0 →
      ¬ConjugateAt n F (fun t=>(P.flow (x,(F.F x v.val)⁻¹ • v.val) t).1) (F.F x v.val))
    (c : ℝ→RoundSphereType n)
    (hc : ∀ t∈Ioo (0:ℝ) 1,DifferentiableAt ℝ (fun r=>(c r).val) t)
    (M : ℝ) (hM : 0≤M)
    (hSpeed : ∀ t∈Ioo (0:ℝ) 1,F.F (c t).val (deriv (fun r=>(c r).val) t)≤M)
    (a : collapseTangentSubmodule x) (T : ℝ) (hT : T∈Icc (0:ℝ) 1)
    (L : BoundedPartialLift (actualRadialExp P x hx) c a T) :
    F.F x (L.curve T).val≤F.F x a.val+M := by
  let r := fun t=>F.F x (L.curve t).val
  have hR : ContinuousOn r (Icc 0 T) :=
    (actualBoundaryTangentNormContinuous hn F hAtlas x hx).comp_continuousOn L.continuousCurve
  have hN (t : ℝ) (ht : t∈Icc 0 T) : 0≤r t :=
    boundaryNormNonnegative F x (L.curve t).val hx (L.curve t).property
  have hD (t : ℝ) (ht : t∈Ioo 0 T) (hp : 0<r t) :
      DifferentiableAt ℝ r t ∧ deriv r t≤M := by
    have hne : (L.curve t).val≠0 := by
      intro h
      change 0<F.F x (L.curve t).val at hp
      rw [h,F.zero x hx] at hp
      exact (lt_irrefl (0:ℝ)) hp
    have hi : t∈Ioo (0:ℝ) 1 := ⟨ht.1,ht.2.trans_le hT.2⟩
    have hnear : Icc (0:ℝ) T∈nhds t := Icc_mem_nhds ht.1 ht.2
    have hl : ContinuousAt L.curve t := L.continuousCurve.continuousAt hnear
    have he : (fun s=>(actualRadialExp P x hx (L.curve s)).val)=ᶠ[nhds t](fun s=>(c s).val) :=
      Filter.Eventually.mono hnear (fun s hs=>congrArg Subtype.val (L.over s hs))
    obtain ⟨hd,hb⟩ := actualNonconjugateLiftLength P x hx L.curve (fun s=>(c s).val)
      t hl (hc t hi) hne (hNC (L.curve t) hne) he
    exact ⟨hd,hb.trans (hSpeed t hi)⟩
  have h := actualPositiveRadiusGrowth r T M hT.1 hM hR hN hD
  change F.F x (L.curve T).val≤F.F x (L.curve 0).val+M*T at h
  rw [L.initial] at h
  exact h.trans (add_le_add_left (mul_le_of_le_one_right hM hT.2) _)

/-- Complete lifting of a genuine path of bounded forward F-speed,
under the no-conjugate assumption. The compact set is the actual
same-base Finsler gauge ball, with an explicit bound in the tangent
norm, not an arbitrary compactness postulate. -/
theorem actualNoConjugatePathLiftComplete {n : ℕ} (hn : 1<n)
    {F : SphereMetric (Fin (n+1))} {hAtlas : HasAtlas (ι:=Fin (n+1)) n}
    (P : ActualUnitFlowFamily F hAtlas) (x : Vec (Fin (n+1))) (hx : OnSphere x)
    (hf : IsLocalHomeomorph (actualRadialExp P x hx))
    (hNC : ∀ v : collapseTangentSubmodule x, v.val≠0 →
      ¬ConjugateAt n F (fun t=>(P.flow (x,(F.F x v.val)⁻¹ • v.val) t).1) (F.F x v.val))
    (c : ℝ→RoundSphereType n) (hC : Continuous c)
    (hc : ∀ t∈Ioo (0:ℝ) 1,DifferentiableAt ℝ (fun r=>(c r).val) t)
    (M : ℝ) (hM : 0≤M)
    (hSpeed : ∀ t∈Ioo (0:ℝ) 1,F.F (c t).val (deriv (fun r=>(c r).val) t)≤M)
    (a : collapseTangentSubmodule x) (ha : actualRadialExp P x hx a=c 0) :
    Nonempty (BoundedPartialLift (actualRadialExp P x hx) c a 1) := by
  obtain ⟨b,B,hb,hB,hlo,hup,hLip⟩ := actualTangentGaugeNormBounds hn F hAtlas x hx
  let R := (F.F x a.val+M)/b
  let K : Set (collapseTangentSubmodule x) := Metric.closedBall 0 R
  have hK : IsCompact K := isCompact_closedBall _ _
  apply actualBoundedPartialLiftComplete _ c a hf hC ha K hK
  intro T hT L
  have h := actualNoConjugatePartialLiftBound (by omega) P x hx hNC c hc M hM hSpeed a T hT L
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (le_div_iff₀ hb).mpr (by
    calc
      ‖L.curve T‖*b=b*‖L.curve T‖:=by ring
      _≤F.F x (L.curve T).val:=hlo _
      _≤F.F x a.val+M:=h)

end
end HomogeneousRanders
