import HomogeneousRanders.AbstractConstantFlagEndpoint

/-! Terminal unit velocity: actual normal parallel transport is
invertible, and differentiation of the scalar sine angular Jacobi
coefficient at pi gives minus that transport. The resulting
ordinary coordinate inverse theorem proves local homeomorphism. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff

theorem abstractScalarJacobiTerminalDerivative
    (s sp : ℝ→ℝ) (hs : ∀ t,HasDerivAt s (sp t) t)
    (hsp : ∀ t,HasDerivAt sp (-s t) t) (h0 : s 0=0) (h1 : sp 0=1) :
    sp Real.pi= -1 := by
  have he := funext (scalarJacobiInitialZero s sp hs hsp h0 h1)
  have hd := hs Real.pi
  rw [he] at hd
  rw [hd.unique (Real.hasDerivAt_sin Real.pi),Real.cos_pi]

variable {d : ℕ} {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]

theorem abstractMapLocalHomeomorphFromCharts (f : Y→X)
    (h : ∀ y,∃ e : OpenPartialHomeomorph Y (Vec (Fin d)),
      ∃ r : OpenPartialHomeomorph X (Vec (Fin d)),
      y∈e.source ∧ f y∈r.source ∧ ContinuousAt (f∘e.symm) (e y) ∧
      ContDiffAt ℝ 1 (r∘f∘e.symm) (e y) ∧
      Injective (fderiv ℝ (r∘f∘e.symm) (e y))) :
    IsLocalHomeomorph f := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro y
  obtain ⟨e,r,hy,hfy,hc,hs,hd⟩ := h y
  obtain ⟨W,hyW,hWo,hW⟩ := abstractTargetChartInverse (f∘e.symm) (e y) r
    (by simpa only [Function.comp_apply,e.left_inv hy] using hfy) hc
    (by simpa only [Function.comp_assoc] using hs)
    (by simpa only [Function.comp_assoc] using hd)
  let Z := W∩e.target
  have hZo : IsOpen Z := hWo.inter e.open_target
  have hyZ : e y∈Z := ⟨hyW,e.map_source hy⟩
  have hsubW : Z⊆W := inter_subset_left
  have hsubE : Z⊆e.target := inter_subset_right
  let J : Z→Y := fun z=>e.symm z.val
  have hJ : IsOpenEmbedding J :=
    e.symm.isOpenEmbedding_restrict.comp
      ⟨IsEmbedding.inclusion hsubE,by rw [Set.range_inclusion];exact isOpen_induced hZo⟩
  let U := range J
  have hUo : IsOpen U := hJ.isOpen_range
  have hyU : y∈U := ⟨⟨e y,hyZ⟩,e.left_inv hy⟩
  let B : Z≃U := Equiv.ofBijective (fun z=>⟨J z,z,rfl⟩)
    ⟨fun a b h=>hJ.injective (congrArg Subtype.val h),
      fun a=>by obtain ⟨z,hz⟩:=a.property;exact ⟨z,Subtype.ext hz⟩⟩
  have hBc : Continuous B := hJ.continuous.subtype_mk _
  have hBo : IsOpenMap B :=
    ((hJ.isEmbedding.codRestrict U (fun z=>⟨z,rfl⟩)).isOpenEmbedding_of_surjective B.surjective).isOpenMap
  let H := B.toHomeomorphOfContinuousOpen hBc hBo
  have hZ : IsOpenEmbedding (Z.restrict (f∘e.symm)) :=
    hW.comp ⟨IsEmbedding.inclusion hsubW,by rw [Set.range_inclusion];exact isOpen_induced hZo⟩
  have he : U.restrict f=(Z.restrict (f∘e.symm)) ∘ H.symm := by
    funext u
    have hh := congrArg Subtype.val (H.apply_symm_apply u)
    change e.symm (H.symm u).val=u.val at hh
    change f u.val=f (e.symm (H.symm u).val)
    rw [hh]
  refine ⟨U,hUo.mem_nhds hyU,?_⟩
  rw [he]
  exact hZ.comp H.symm.isOpenEmbedding

section Terminal
variable {n : ℕ}

def AbstractTerminalAngularChartData
    (G H : CollapseGauge n) (terminal : AbstractGaugeUnit G→AbstractGaugeUnit H) : Prop :=
  ∀ u,∃ e : OpenPartialHomeomorph (AbstractGaugeUnit G) (Vec (Fin (n-1))),
    ∃ r : OpenPartialHomeomorph (AbstractGaugeUnit H) (Vec (Fin (n-1))),
    u∈e.source ∧ terminal u∈r.source ∧
      ContinuousAt (terminal∘e.symm) (e u) ∧
      ContDiffAt ℝ 1 (r∘terminal∘e.symm) (e u) ∧
      ∃ s sp : ℝ→ℝ,(∀ t,HasDerivAt s (sp t) t) ∧
        (∀ t,HasDerivAt sp (-s t) t) ∧ s 0=0 ∧ sp 0=1 ∧
        ∃ P : Vec (Fin (n-1))≃L[ℝ]Vec (Fin (n-1)),
          fderiv ℝ (r∘terminal∘e.symm) (e u)=sp Real.pi • (P : Vec (Fin (n-1))→L[ℝ]Vec (Fin (n-1)))

theorem abstractTerminalAngularLocalHomeomorph
    (G H : CollapseGauge n) (terminal : AbstractGaugeUnit G→AbstractGaugeUnit H)
    (h : AbstractTerminalAngularChartData G H terminal) :
    IsLocalHomeomorph terminal := by
  apply abstractMapLocalHomeomorphFromCharts
  intro u
  obtain ⟨e,r,he,hr,hc,hs,s,sp,hds,hdsp,h0,h1,P,hEq⟩ := h u
  refine ⟨e,r,he,hr,hc,hs,?_⟩
  rw [hEq,abstractScalarJacobiTerminalDerivative s sp hds hdsp h0 h1]
  intro a b hab
  change (-1:ℝ) • P a=(-1:ℝ) • P b at hab
  apply P.injective
  simpa only [neg_one_smul,neg_inj] using hab

end Terminal
end
end HomogeneousRanders
