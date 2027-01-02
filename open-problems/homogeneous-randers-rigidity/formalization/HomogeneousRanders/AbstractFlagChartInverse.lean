import HomogeneousRanders.AbstractCompleteCoverFlow
import HomogeneousRanders.JacobiScalar
import HomogeneousRanders.ActualRadialExpLocalHomeomorph

/-! Coordinate inverse theorem for an arbitrary target space with
actual local Euclidean charts. The radial-plus-angular splitting
and the scalar Jacobi differential equation prove injectivity;
a local homeomorphism is not postulated as the exponential input. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
variable {n : ℕ}

theorem abstractConstantFlagRadialInjective
    (r : ℝ) (hr : 0<r) (hrπ : r<Real.pi)
    (s sp : ℝ→ℝ) (hs : ∀ t,HasDerivAt s (sp t) t)
    (hsp : ∀ t,HasDerivAt sp (-s t) t) (hs0 : s 0=0) (hsp0 : sp 0=1)
    (D A P : Vec (Fin n)→L[ℝ]Vec (Fin n))
    (a ℓ : Vec (Fin n)→L[ℝ]ℝ) (v : Vec (Fin n))
    (hSplit : ∀ w,D w=a w • v+s r • P (A w))
    (hℓv : ℓ v=1) (hNormal : ∀ w,ℓ (P (A w))=0)
    (hP : Injective P) (hDecompose : ∀ w,a w=0→A w=0→w=0) :
    Injective D := by
  have hsr := scalarJacobiInitialZero s sp hs hsp hs0 hsp0 r
  have hn : s r≠0 := hsr.symm ▸ (Real.sin_pos_of_pos_of_lt_pi hr hrπ).ne'
  intro u w huw
  have hD : D (u-w)=0 := by rw [map_sub,huw,sub_self]
  have he := hSplit (u-w)
  rw [hD] at he
  have hℓ := congrArg ℓ he
  simp only [map_zero,map_add,map_smul,smul_eq_mul,hℓv,hNormal,mul_one,mul_zero,add_zero] at hℓ
  have ha : a (u-w)=0 := hℓ.symm
  rw [ha,zero_smul,zero_add] at he
  have hPA : P (A (u-w))=0 := (smul_eq_zero.mp he.symm).resolve_left hn
  have hAA : A (u-w)=0 := hP (by rw [hPA,map_zero])
  exact sub_eq_zero.mp (hDecompose _ ha hAA)

section GenericChart
variable {X : Type*} [TopologicalSpace X]

/-- A continuous map with a true invertible derivative in a target
coordinate chart is a local homeomorphism at that point. -/
theorem abstractTargetChartInverse (exp : Vec (Fin n)→X) (v : Vec (Fin n))
    (e : OpenPartialHomeomorph X (Vec (Fin n)))
    (hv : exp v∈e.source) (hcont : ContinuousAt exp v)
    (hsmooth : ContDiffAt ℝ 1 (e ∘ exp) v)
    (hD : Injective (fderiv ℝ (e ∘ exp) v)) :
    ∃ W : Set (Vec (Fin n)),v∈W ∧ IsOpen W ∧ IsOpenEmbedding (W.restrict exp) := by
  let f := e ∘ exp
  let D := fderiv ℝ f v
  let B := (LinearEquiv.ofBijective D.toLinearMap ⟨hD,(LinearMap.injective_iff_surjective).mp hD⟩).toContinuousLinearEquiv
  have hStrict : HasStrictFDerivAt f (B : Vec (Fin n)→L[ℝ]Vec (Fin n)) v :=
    hsmooth.hasStrictFDerivAt (by norm_num)
  let E := hStrict.toOpenPartialHomeomorph f
  have hvE : v∈E.source := hStrict.mem_toOpenPartialHomeomorph_source
  have hN : exp ⁻¹' e.source∈nhds v := hcont.eventually (e.open_source.mem_nhds hv)
  obtain ⟨U,hU,hUo,hUv⟩ := mem_nhds_iff.mp hN
  let W := U∩E.source
  have hWo : IsOpen W := hUo.inter E.open_source
  have hvW : v∈W := ⟨hUv,hvE⟩
  have hSub : W⊆E.source := inter_subset_right
  have hf : IsOpenEmbedding (W.restrict f) :=
    E.isOpenEmbedding_restrict.comp
      ⟨IsEmbedding.inclusion hSub,by rw [Set.range_inclusion];exact isOpen_induced hWo⟩
  let J : W→e.target := fun w=>⟨f w.val,e.map_source (hU w.property.1)⟩
  have hJ : IsOpenEmbedding J := by
    apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    refine ⟨hf.continuous.subtype_mk _,fun a b h=>hf.injective (congrArg Subtype.val h),?_⟩
    intro S hS
    have he : J '' S=(Subtype.val : e.target→Vec (Fin n)) ⁻¹' ((W.restrict f) '' S) := by
      ext z
      constructor
      · rintro ⟨a,ha,rfl⟩;exact ⟨a,ha,rfl⟩
      · rintro ⟨a,ha,he⟩;exact ⟨a,ha,Subtype.ext he⟩
    rw [he]
    exact (hf.isOpenMap _ hS).preimage continuous_subtype_val
  let R : e.target→X := fun a=>e.symm a.val
  have hR : IsOpenEmbedding R := e.symm.isOpenEmbedding_restrict
  have he : W.restrict exp=R ∘ J := by
    funext w
    change exp w.val=e.symm (e (exp w.val))
    exact (e.left_inv (hU w.property.1)).symm
  refine ⟨W,hvW,hWo,?_⟩
  rw [he]
  exact hR.comp hJ

theorem abstractTargetChartFullLocalHomeomorph
    (exp : Vec (Fin n)→X) (G : CollapseGauge n) (T : ℝ)
    (h : ∀ v,G.N v<T→∃ e : OpenPartialHomeomorph X (Vec (Fin n)),
      exp v∈e.source ∧ ContinuousAt exp v ∧ ContDiffAt ℝ 1 (e∘exp) v ∧
        Injective (fderiv ℝ (e∘exp) v)) :
    IsLocalHomeomorphOn exp {v | G.N v<T} := by
  apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mpr
  intro v hv
  obtain ⟨e,he,hc,hs,hd⟩ := h v hv
  obtain ⟨W,hvW,hWo,hW⟩ := abstractTargetChartInverse exp v e he hc hs hd
  exact ⟨W,hWo.mem_nhds hvW,hW⟩

end GenericChart
end
end HomogeneousRanders
