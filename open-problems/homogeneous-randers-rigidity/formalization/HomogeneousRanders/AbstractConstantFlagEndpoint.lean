import HomogeneousRanders.AbstractFlagChartInverse

/-! The common endpoint in a general target is derived from the
actual constant-curvature scalar angular variation, without a
sphere topology premise. The punctured tangent vector space is
connected in every dimension at least two. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
variable {n : ℕ}

instance abstractGaugeUnitTopology (G : CollapseGauge n) : TopologicalSpace (AbstractGaugeUnit G) :=
  inferInstanceAs (TopologicalSpace {v : Vec (Fin n) // G.N v=1})
instance abstractGaugeUnitHausdorff (G : CollapseGauge n) : T2Space (AbstractGaugeUnit G) := by
  unfold AbstractGaugeUnit; exact inferInstanceAs (T2Space {v : Vec (Fin n) // G.N v=1})

theorem abstractPuncturedTangentPathConnected (hn : 2≤n) :
    PathConnectedSpace (({0} : Set (Vec (Fin n)))ᶜ : Set (Vec (Fin n))) := by
  have hr : 1<Module.rank ℝ (Vec (Fin n)) := by
    apply Module.lt_rank_of_lt_finrank
    rw [Module.finrank_fin_fun]
    omega
  exact isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_compl_singleton_of_one_lt_rank hr (0 : Vec (Fin n)))

theorem abstractGaugeUnitPathConnected (hn : 2≤n) (G : CollapseGauge n) :
    PathConnectedSpace (AbstractGaugeUnit G) := by
  letI := abstractPuncturedTangentPathConnected hn
  let K := ({0}:Set (Vec (Fin n)))ᶜ
  let f : K→AbstractGaugeUnit G := fun v=>
    abstractGaugeNormalize G v.val (G.positiveN v.val v.property)
  have hc : Continuous f := by
    apply Continuous.subtype_mk
    apply Continuous.smul
    · exact (G.continuousN.comp continuous_subtype_val).inv₀
        (fun v=>(G.positiveN v.val v.property).ne')
    · exact continuous_subtype_val
  have hs : Surjective f := by
    intro u
    have hu : u.val≠0 := by intro h;have he:=u.property;rw [h,G.zeroN] at he;norm_num at he
    refine ⟨⟨u.val,hu⟩,?_⟩
    apply Subtype.ext
    change (G.N u.val)⁻¹ • u.val=u.val
    rw [u.property,inv_one,one_smul]
  exact hs.pathConnectedSpace hc

theorem abstractGaugeUnitCompact (hn : 1≤n) (G : CollapseGauge n) :
    CompactSpace (AbstractGaugeUnit G) := by
  have hc := abstractGaugeDiskCompact hn G 1
  have hClosed : IsClosed {v : Vec (Fin n) | G.N v=1} :=
    isClosed_eq G.continuousN continuous_const
  exact isCompact_iff_compactSpace.mp (hc.of_isClosed_subset hClosed (fun _ hv=>hv.le))

section AbstractEndpoint
variable {X : Type*} [TopologicalSpace X]

/-- On a nonzero tangent direction, actual angular variation in a
target chart has the constant-curvature scalar Jacobi coefficient.
This records the local derivative, not its vanishing or a common
endpoint. -/
def AbstractConstantAngularEndpointData (E : Vec (Fin n)→X) : Prop :=
  ContinuousOn E (({0} : Set (Vec (Fin n)))ᶜ) ∧
  (∀ e : OpenPartialHomeomorph X (Vec (Fin n)),∀ v, v≠0→E v∈e.source →
    ∃ s sp : ℝ→ℝ,
      (∀ t,HasDerivAt s (sp t) t) ∧ (∀ t,HasDerivAt sp (-s t) t) ∧
      s 0=0 ∧ sp 0=1 ∧
      ∃ L : Vec (Fin n)→L[ℝ]Vec (Fin n),
        HasFDerivAt (e ∘ E) (s Real.pi • L) v)

theorem abstractConstantAngularEndpointDerivativeZero [T2Space X]
    (E : Vec (Fin n)→X) (hE : AbstractConstantAngularEndpointData E)
    (e : OpenPartialHomeomorph X (Vec (Fin n)))
    (v : Vec (Fin n)) (hv : v≠0) (he : E v∈e.source) :
    HasFDerivAt (e ∘ E) (0 : Vec (Fin n) →L[ℝ] Vec (Fin n)) v := by
  obtain ⟨s,sp,hs,hsp,hs0,hsp0,L,hD⟩ := hE.2 e v hv he
  rw [scalarJacobiInitialZero s sp hs hsp hs0 hsp0,Real.sin_pi,zero_smul] at hD
  exact hD

variable [T2Space X]
theorem abstractConstantAngularEndpointLocallyConstant
    (E : Vec (Fin n)→X) (hE : AbstractConstantAngularEndpointData E)
    (hChart : ∀ x : X,∃ e : OpenPartialHomeomorph X (Vec (Fin n)),x∈e.source)
    (v : Vec (Fin n)) (hv : v≠0) :
    ∀ᶠ w in nhds v,w≠0→E w=E v := by
  let K := ({0}:Set (Vec (Fin n)))ᶜ
  have hKo : IsOpen K := isClosed_singleton.isOpen_compl
  have hvK : v∈K := hv
  have hcont : ContinuousAt E v := (hE.1 v hvK).continuousAt (hKo.mem_nhds hvK)
  obtain ⟨e,he⟩ := hChart (E v)
  have hN : E ⁻¹' e.source ∩ K∈nhds v :=
    inter_mem (hcont.eventually (e.open_source.mem_nhds he)) (hKo.mem_nhds hvK)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hN
  have hd : ∀ w∈Metric.ball v r,DifferentiableAt ℝ (e ∘ E) w := by
    intro w hw
    exact (abstractConstantAngularEndpointDerivativeZero E hE e w (hsub hw).2 (hsub hw).1).differentiableAt
  have hb : ∀ w∈Metric.ball v r,‖fderiv ℝ (e ∘ E) w‖≤(0:ℝ) := by
    intro w hw
    rw [(abstractConstantAngularEndpointDerivativeZero E hE e w (hsub hw).2 (hsub hw).1).fderiv]
    simp
  filter_upwards [Metric.ball_mem_nhds v hr] with w hw _
  have h := (convex_ball v r).norm_image_sub_le_of_norm_fderiv_le hd hb
    (Metric.mem_ball_self hr) hw
  have heq : e (E w)=e (E v) := by
    change ‖e (E w)-e (E v)‖≤0*‖w-v‖ at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using h) (norm_nonneg _)))
  exact e.injOn (hsub hw).1 he heq

theorem abstractConstantAngularEndpointCommon
    (hn : 2≤n) (E : Vec (Fin n)→X) (hE : AbstractConstantAngularEndpointData E)
    (hChart : ∀ x : X,∃ e : OpenPartialHomeomorph X (Vec (Fin n)),x∈e.source) :
    ∃ y : X,∀ v,v≠0→E v=y := by
  let K := ({0}:Set (Vec (Fin n)))ᶜ
  letI : PathConnectedSpace K := abstractPuncturedTangentPathConnected hn
  let u : Vec (Fin n) := fun _=>1
  have hu : u≠0 := by
    intro h
    have he := congrFun h (⟨0,by omega⟩ : Fin n)
    norm_num [u] at he
  let S : Set K := {v | E v.val=E u}
  have hC : IsClosed S := isClosed_eq
    (hE.1.comp_continuous continuous_subtype_val (fun v=>v.property)) continuous_const
  have hO : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro v hv
    have h := abstractConstantAngularEndpointLocallyConstant E hE hChart v.val v.property
    filter_upwards [continuous_subtype_val.continuousAt.eventually h] with w hw
    exact (hw w.property).trans hv
  have he : S=univ := IsClopen.eq_univ ⟨hC,hO⟩ ⟨⟨u,hu⟩,rfl⟩
  refine ⟨E u,?_⟩
  intro v hv
  have hh : (⟨v,hv⟩ : K)∈S := by rw [he];trivial
  exact hh

/-- A terminal local homeomorphism of indicatrices is onto by
compactness and connectedness. Backward flow uniqueness supplies
its injectivity; bijectivity is consequently not an assumption. -/
theorem abstractTerminalIndicatrixBijective (hn : 2≤n)
    (G H : CollapseGauge n) (terminal : AbstractGaugeUnit G→AbstractGaugeUnit H)
    (hlocal : IsLocalHomeomorph terminal) (hback : Injective terminal) :
    Bijective terminal := by
  letI := abstractGaugeUnitCompact (by omega : 1≤n) G
  letI := abstractGaugeUnitPathConnected hn H
  have hC : IsClosed (range terminal) := (isCompact_range hlocal.continuous).isClosed
  have hO : IsOpen (range terminal) := by
    rw [←image_univ]
    exact hlocal.isOpenMap _ isOpen_univ
  let u := Classical.choice (abstractGaugeUnitNonempty (by omega : 1≤n) G)
  have he : range terminal=univ := IsClopen.eq_univ ⟨hC,hO⟩ ⟨terminal u,u,rfl⟩
  refine ⟨hback,fun w => ?_⟩
  have hw : w∈range terminal := by rw [he];trivial
  exact hw

end AbstractEndpoint
end
end HomogeneousRanders
