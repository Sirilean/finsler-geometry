import HomogeneousRanders.ActualExpBoundedPathLift

/-! Complete lifting of the actual coordinate radial segments
produces inverse sections, with genuine continuity and disjoint
sheets. This is the noncompact-source covering argument; unlike
the compact quotient proof it makes no finiteness assertion about
a fibre. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology

section Sections
variable {E X : Type*} [TopologicalSpace E] [T2Space E] [TopologicalSpace X] [T2Space X]
variable {f : E→X}

omit [T2Space X] in
/-- Continuity of the end of a lift in a continuous family of
target paths with fixed initial lift. To prove this, choose a
Lebesgue number for the preimages of actual inverse charts along
the fixed reference lift. On every small subinterval, compactness
makes membership in the corresponding target chart uniform for
nearby parameters, and uniqueness identifies the entire lifted
subinterval with that inverse chart. -/
theorem actualLiftEndpointParameterContinuous {Y : Type*} [TopologicalSpace Y]
    (hf : IsLocalHomeomorph f) (H : Y×ℝ→X) (hH : Continuous H) (a : E)
    (L : ∀ y : Y,BoundedPartialLift f (fun t => H (y,t)) a 1) :
    Continuous (fun y => (L y).curve 1) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro y₀
  let u := actualClampedLift f (fun t=>H (y₀,t)) a (L y₀)
  have hu : Continuous u := actualClampedLiftContinuous f (fun t=>H (y₀,t)) a (L y₀)
  have heq (t : ℝ) (ht : t∈Icc 0 1) : u t=(L y₀).curve t :=
    actualClampedLiftEq f (fun t=>H (y₀,t)) a (L y₀) t ht
  let e : ℝ→OpenPartialHomeomorph E X := fun t => Classical.choose (hf (u t))
  have he (t : ℝ) : u t∈(e t).source ∧ f=e t := Classical.choose_spec (hf (u t))
  let C : ℝ→Set ℝ := fun t => u ⁻¹' (e t).source
  have hCo : ∀ t,IsOpen (C t) := fun t => (e t).open_source.preimage hu
  have hCov : Icc (0:ℝ) 1⊆⋃t,C t := fun t _ => mem_iUnion.mpr ⟨t,(he t).1⟩
  obtain ⟨δ,hδ,hLeb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hCo hCov
  have hsmall (l r : ℝ) (hl : l∈Icc 0 1) (hr : r∈Icc 0 1)
      (hlr : l≤r) (hlen : r-l<δ)
      (hlCont : ContinuousAt (fun y=> (L y).curve l) y₀) :
      ContinuousAt (fun y=> (L y).curve r) y₀ := by
    obtain ⟨i,hi⟩ := hLeb l hl
    have hsource (t : ℝ) (ht : t∈Icc l r) : (L y₀).curve t∈(e i).source := by
      have hti : t∈Icc (0:ℝ) 1 := ⟨hl.1.trans ht.1,ht.2.trans hr.2⟩
      rw [←heq t hti]
      apply hi
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2]
    have hTgt (t : ℝ) (ht : t∈Icc l r) : H (y₀,t)∈(e i).target := by
      have hOver := (L y₀).over t ⟨hl.1.trans ht.1,ht.2.trans hr.2⟩
      rw [←hOver,congrFun (he i).2 ((L y₀).curve t)]
      exact (e i).map_source (hsource t ht)
    have hTgtEv : ∀ᶠ y in nhds y₀,∀ t∈Icc l r,H (y,t)∈(e i).target :=
      isCompact_Icc.eventually_forall_of_forall_eventually
        (fun t ht=>hH.continuousAt.eventually ((e i).open_target.mem_nhds (hTgt t ht)))
    have hSourceEv : ∀ᶠ y in nhds y₀,(L y).curve l∈(e i).source :=
      hlCont.eventually ((e i).open_source.mem_nhds (hsource l ⟨le_rfl,hlr⟩))
    have hevent : (fun y => (L y).curve r)=ᶠ[nhds y₀](fun y => (e i).symm (H (y,r))) := by
      filter_upwards [hSourceEv,hTgtEv] with y hy hyt
      let g := fun t => (e i).symm (H (y,t))
      have hG : ContinuousOn g (Icc l r) :=
        (e i).continuousOn_invFun.comp (hH.comp (continuous_const.prodMk continuous_id)).continuousOn hyt
      have hL : ContinuousOn (L y).curve (Icc l r) :=
        (L y).continuousCurve.mono (fun _ ht => ⟨hl.1.trans ht.1,ht.2.trans hr.2⟩)
      have hOver (t : ℝ) (ht : t∈Icc l r) : f ((L y).curve t)=f (g t) := by
        rw [(L y).over t ⟨hl.1.trans ht.1,ht.2.trans hr.2⟩,congrFun (he i).2 (g t)]
        exact ((e i).right_inv (hyt t ht)).symm
      have hInit : (L y).curve l=g l := by
        change (L y).curve l=(e i).symm (H (y,l))
        rw [←(L y).over l hl,congrFun (he i).2 ((L y).curve l),(e i).left_inv hy]
      exact actualLocalLiftUniqueInterval f hf l r hlr _ _ hL hG hOver hInit
        r ⟨hlr,le_rfl⟩
    have hGCont : ContinuousAt (fun y => (e i).symm (H (y,r))) y₀ :=
      ((e i).continuousOn_invFun.continuousAt ((e i).open_target.mem_nhds (hTgt r ⟨hlr,le_rfl⟩))).comp (f := fun y => H (y,r))
        (show ContinuousAt (fun y => H (y,r)) y₀ from (hH.comp (continuous_id.prodMk continuous_const)).continuousAt)
    exact hGCont.congr hevent.symm
  have hind : ∀ k : ℕ,∀ l r : ℝ,l∈Icc (0:ℝ) 1 → r ∈Icc (0:ℝ) 1 → l≤r→
      r-l<δ*((k:ℝ)+1)→ContinuousAt (fun y=>(L y).curve l) y₀→
      ContinuousAt (fun y=>(L y).curve r) y₀ := by
    intro k
    induction k with
    | zero =>
      intro l r hl hr hlr hlen hc
      exact hsmall l r hl hr hlr (by simpa using hlen) hc
    | succ k ih =>
      intro l r hl hr hlr hlen hc
      let m := (l+r)/2
      have hlm : l≤m := by dsimp [m];linarith
      have hmr : m≤r := by dsimp [m];linarith
      have hm : m∈Icc (0:ℝ) 1 := ⟨hl.1.trans hlm,hmr.trans hr.2⟩
      have hkd : 0≤δ*(k:ℝ) := mul_nonneg hδ.le (by positivity)
      have h₁ : m-l<δ*((k:ℝ)+1) := by push_cast at hlen;dsimp [m];nlinarith
      have h₂ : r-m<δ*((k:ℝ)+1) := by push_cast at hlen;dsimp [m];nlinarith
      exact ih m r hm hr hmr h₂ (ih l m hl hm hlm h₁ hc)
  obtain ⟨k,hk⟩ := exists_nat_gt (1/δ)
  have hlen : (1:ℝ)-0<δ*((k:ℝ)+1) := by
    have h := (div_lt_iff₀ hδ).mp hk
    nlinarith
  have h0 : ContinuousAt (fun y => (L y).curve 0) y₀ := by
    have he : (fun y => (L y).curve 0)=(fun _ : Y => a) := funext (fun y=>(L y).initial)
    rw [he]
    exact continuousAt_const
  exact hind k 0 1 (by norm_num) (by norm_num) zero_le_one hlen h0

omit [T2Space E] [T2Space X] in
/-- A continuous local inverse section of a local homeomorphism
over an open subset has open image. -/
theorem actualLiftSectionOpen (hf : IsLocalHomeomorph f) (U : Set X) (hU : IsOpen U)
    (s : U→E) (hs : Continuous s) (hsec : ∀ u,f (s u)=u.val) :
    IsOpen (range s) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨u,rfl⟩
  obtain ⟨e,hu,he⟩ := hf (s u)
  have hlocal : {v : U | s v∈e.source}∈nhds u := hs.continuousAt.preimage_mem_nhds
    (e.open_source.mem_nhds hu)
  let V : Set U := {v | s v∈e.source}
  have hVo : IsOpen V := e.open_source.preimage hs
  have hVI : IsOpen ((Subtype.val : U→X) '' V) := hU.isOpenMap_subtype_val _ hVo
  have hUn : f (s u)∈(Subtype.val : U→X) '' V := ⟨u,hu,(hsec u).symm⟩
  have hN : e.source ∩ f ⁻¹' ((Subtype.val : U→X) '' V)∈nhds (s u) :=
    (e.open_source.inter (hVI.preimage hf.continuous)).mem_nhds ⟨hu,hUn⟩
  filter_upwards [hN] with w hw
  obtain ⟨v,hv,hvw⟩ := hw.2
  refine ⟨v, e.injOn hv hw.1 ?_⟩
  rw [←he,hsec,hvw]

omit [T2Space E] [T2Space X] in
/-- Direct disjoint-sheet construction from actual inverse sections.
The fibres may be infinite, but are discrete by the actual local
homeomorphism. -/
theorem actualLocalHomeomorphCoveringFromSections
    (hf : IsLocalHomeomorph f)
    (h : ∀ x : X,∃ U : Set X, x∈U ∧ IsOpen U ∧
      ∃ s : (f ⁻¹' ({x}:Set X))→U→E,
        (∀ i,Continuous (s i)) ∧ (∀ i u,f (s i u)=u.val) ∧
        (∀ a : f ⁻¹' U,∃! i : f ⁻¹' ({x}:Set X),a.val∈range (s i))) :
    IsCoveringMap f := by
  classical
  intro x
  obtain ⟨U,hx,hU,s,hC,hsec,hcover⟩ := h x
  let F := f ⁻¹' ({x}:Set X)
  letI : DiscreteTopology F := localHomeomorphFiberDiscrete hf x
  let S : F→Set E := fun i => range (s i)
  have hSo : ∀ i,IsOpen (S i) := fun i => actualLiftSectionOpen hf U hU (s i) (hC i) (hsec i)
  let index : (f ⁻¹' U)→F := fun a => Classical.choose (hcover a)
  have hindex (a : f ⁻¹' U) : a.val∈S (index a) := (Classical.choose_spec (hcover a)).1
  have huniq (a : f ⁻¹' U) (i : F) (hi : a.val∈S i) : i=index a :=
    (Classical.choose_spec (hcover a)).2 i hi
  let back : U×F→E := fun p => s p.2 p.1
  let Fwd : (f ⁻¹' U)→U×F := fun a => (⟨f a.val,a.property⟩,index a)
  let Inv : U×F→(f ⁻¹' U) := fun p => ⟨back p,by change f (s p.2 p.1)∈U;rw [hsec];exact p.1.property⟩
  have hindexC : Continuous index := by
    apply continuous_discrete_rng.mpr
    intro i
    have he : index ⁻¹' {i}=(Subtype.val : (f ⁻¹' U)→E) ⁻¹' S i := by
      ext a
      simp only [mem_preimage,mem_singleton_iff]
      constructor
      · intro h;rw [←h];exact hindex a
      · intro h;exact (huniq a i h).symm
    rw [he];exact (hSo i).preimage continuous_subtype_val
  have hbackC : Continuous back := by
    apply continuous_prod_of_discrete_right.mpr
    intro i
    exact hC i
  let H : (f ⁻¹' U)≃ₜ U×F :=
    { toFun := Fwd
      invFun := Inv
      left_inv := fun a => by
        apply Subtype.ext
        obtain ⟨u,hu⟩ := hindex a
        have hfu : u=⟨f a.val,a.property⟩ := Subtype.ext (by rw [←hsec (index a) u,hu])
        change s (index a) ⟨f a.val,a.property⟩=a.val
        rw [←hfu]
        exact hu
      right_inv := fun p => by
        apply Prod.ext
        · exact Subtype.ext (hsec p.2 p.1)
        · exact (huniq (Inv p) p.2 ⟨p.1,rfl⟩).symm
      continuous_toFun := (hf.continuous.comp continuous_subtype_val).subtype_mk
        (fun a : f ⁻¹' U=>a.property) |>.prodMk hindexC
      continuous_invFun := hbackC.subtype_mk _ }
  exact ⟨inferInstance,U,hx,hU,hU.preimage hf.continuous,H,fun _=>rfl⟩

omit [T2Space X] in
/-- The actual lifted coordinate radial segment and its actual
reverse are enough to make a section system. Reversal and
uniqueness, not properness of the map, gives exhaustion and
disjointness. -/
theorem actualLocalHomeomorphCoveringFromRadialLifts
    (hf : IsLocalHomeomorph f)
    (h : ∀ x : X,∃ U : Set X,x∈U ∧ IsOpen U ∧
      ∃ H : U×ℝ→X,Continuous H ∧
        (∀ u,H (u,0)=x) ∧ (∀ u,H (u,1)=u.val) ∧
        (∀ i : f ⁻¹' ({x}:Set X),∀ u : U,
          Nonempty (BoundedPartialLift f (fun t=>H (u,t)) i.val 1)) ∧
        (∀ a : f ⁻¹' U,Nonempty (BoundedPartialLift f
          (fun t=>H (⟨f a.val,a.property⟩,1-t)) a.val 1))) :
    IsCoveringMap f := by
  classical
  apply actualLocalHomeomorphCoveringFromSections hf
  intro x
  obtain ⟨U,hx,hU,H,hHC,h0,h1,hLift,hReverse⟩ := h x
  let F := f ⁻¹' ({x}:Set X)
  let L : ∀ i : F,∀ u : U,BoundedPartialLift f (fun t=>H (u,t)) i.val 1 :=
    fun i u=>Classical.choice (hLift i u)
  let s : F→U→E := fun i u => (L i u).curve 1
  have hsC : ∀ i,Continuous (s i) := fun i=>actualLiftEndpointParameterContinuous hf H hHC i.val (L i)
  have hs (i : F) (u : U) : f (s i u)=u.val := by
    change f ((L i u).curve 1)=u.val
    rw [(L i u).over 1 (by norm_num),h1]
  refine ⟨U,hx,hU,s,hsC,hs,?_⟩
  intro a
  let u : U := ⟨f a.val,a.property⟩
  let R := Classical.choice (hReverse a)
  let i : F := ⟨R.curve 1,by
    change f (R.curve 1)∈({x}:Set X)
    rw [R.over 1 (by norm_num),sub_self,h0]
    exact mem_singleton _⟩
  let r := fun t => R.curve (1-t)
  have hrC : ContinuousOn r (Icc 0 1) :=
    R.continuousCurve.comp (continuous_const.sub continuous_id).continuousOn (fun t ht=>⟨by linarith [ht.2],by linarith [ht.1]⟩)
  have hrOver (t : ℝ) (ht : t∈Icc 0 1) : f (r t)=H (u,t) := by
    change f (R.curve (1-t))=H (u,t)
    rw [R.over (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩]
    have he : 1-(1-t)=t := by ring
    rw [he]
  have hr0 : r 0=i.val := by simp [r,i]
  have hr1 : r 1=a.val := by simp [r,R.initial]
  have hEq : ∀ t∈Icc (0:ℝ) 1,r t=(L i u).curve t :=
    actualLocalLiftUniqueInterval f hf 0 1 zero_le_one
      r (L i u).curve hrC (L i u).continuousCurve
      (fun t ht=>(hrOver t ht).trans ((L i u).over t ht).symm) (hr0.trans (L i u).initial.symm)
  refine ⟨i,⟨u,(hEq 1 (by norm_num)).symm.trans hr1⟩,?_⟩
  intro j hj
  obtain ⟨w,hw⟩ := hj
  have huw : w=u := Subtype.ext (by rw [←hs j w,hw])
  subst w
  let v := fun t => (L j u).curve (1-t)
  have hvC : ContinuousOn v (Icc 0 1) :=
    (L j u).continuousCurve.comp (continuous_const.sub continuous_id).continuousOn
      (fun t ht=>⟨by linarith [ht.2],by linarith [ht.1]⟩)
  have hvEq (t : ℝ) (ht : t∈Icc 0 1) : f (v t)=f (R.curve t) := by
    change f ((L j u).curve (1-t))=f (R.curve t)
    rw [(L j u).over (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩,R.over t ht]
  have hv0 : v 0=R.curve 0 := by simpa [v,R.initial] using hw
  have hV := actualLocalLiftUniqueInterval f hf 0 1 zero_le_one
    v R.curve hvC R.continuousCurve hvEq hv0 1 (by norm_num)
  apply Subtype.ext
  simpa [v,i,(L j u).initial] using hV

end Sections
end
end HomogeneousRanders
