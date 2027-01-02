import HomogeneousRanders.ActualGlobalAmbientFlow
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The actual local chart spray extensions can be glued to one
smooth compactly supported ambient extension. The construction
uses finitely many genuine smooth bump functions, all supported
within their actual agreement neighborhoods. The denominator
is strictly positive globally and equals the original sum
on the compact unit locus. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set

theorem smoothBumpLocalizedProduct
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [HasContDiffBump E]
    (x : E) (b : ContDiffBump x) (A : E → G) (U : Set E)
    (hU : IsOpen U) (hsub : Metric.closedBall x b.rOut⊆U)
    (hA : ContDiffOn ℝ ∞ A U) :
    ContDiff ℝ ∞ (fun z => b z • A z) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z∈Metric.closedBall x b.rOut
  · exact b.contDiffAt.smul (hA.contDiffAt (hU.mem_nhds (hsub hz)))
  · have he : (fun w => b w • A w)=ᶠ[nhds z] (fun _ => (0:G)) := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
      change w ∉ Metric.closedBall x b.rOut at hw
      have hn : w∉Metric.ball x b.rOut := fun h => hw (Metric.ball_subset_closedBall h)
      have hb : b w=0 := by
        have he : w∉Function.support b := by rwa [b.support_eq]
        exact Function.notMem_support.mp he
      simp [hb]
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem smoothCompactExtensionOfOpenLocal
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ E]
    (K : Set E) (hK : IsCompact K) (f : E → G)
    (hlocal : ∀ x∈K, ∃ A : E→G, ∀ᶠ y in nhds x,
      ContDiffAt ℝ ∞ A y ∧ (y∈K → f y=A y)) :
    ∃ A : E→G, ContDiff ℝ ∞ A ∧ HasCompactSupport A ∧ EqOn f A K := by
  classical
  have hneigh : ∀ x : K, ∃ A : E→G, ∃ U : Set E, IsOpen U ∧ x.val∈U ∧
      ContDiffOn ℝ ∞ A U ∧ EqOn f A (K∩U) := by
    intro x
    obtain ⟨A,hA⟩ := hlocal x.val x.property
    obtain ⟨U,hU,hUo,hUx⟩ := eventually_nhds_iff.mp hA
    exact ⟨A,U,hUo,hUx,fun y hy => (hU y hy).1.contDiffWithinAt,
      fun y hy => (hU y hy.2).2 hy.1⟩
  choose A U hU hxU hAU heq using hneigh
  have hballs : ∀ x : K, ∃ r : ℝ, 0<r ∧ Metric.closedBall x.val (2*r)⊆U x := by
    intro x
    obtain ⟨s,hs,hsU⟩ := Metric.mem_nhds_iff.mp ((hU x).mem_nhds (hxU x))
    refine ⟨s/3,by positivity,?_⟩
    intro y hy
    exact hsU (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (by linarith)))
  choose r hr hsub using hballs
  let B := fun x : K => Metric.ball x.val (r x)
  have hcover : K⊆⋃ x : K, B x := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,Metric.mem_ball_self (hr _)⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover B (fun _ => Metric.isOpen_ball) hcover
  let b := fun x : K => (⟨r x,2*r x,hr x,by linarith [hr x]⟩ : ContDiffBump x.val)
  let W := fun y => ∑ x∈s, b x y
  let G := fun y => ∑ x∈s, b x y • A x y
  have hW : ContDiff ℝ ∞ W := ContDiff.sum (fun x hx => (b x).contDiff)
  have hG : ContDiff ℝ ∞ G := ContDiff.sum (fun x hx =>
    smoothBumpLocalizedProduct x.val (b x) (A x) (U x) (hU x) (hsub x) (hAU x))
  have hWn : ∀ y, 0≤W y := fun y => Finset.sum_nonneg (fun x hx => (b x).nonneg)
  have hW1 : ∀ y∈K, 1≤W y := by
    intro y hy
    obtain ⟨x,hx,hyx⟩ := mem_iUnion₂.mp (hs hy)
    have hxB : y∈Metric.closedBall x.val (b x).rIn := Metric.ball_subset_closedBall hyx
    have hby : b x y=1 := (b x).one_of_mem_closedBall hxB
    rw [←hby]
    exact Finset.single_le_sum (fun i hi => (b i).nonneg) hx
  let D := fun y => W y+(1-Real.smoothTransition (W y))
  have hDc : ContDiff ℝ ∞ D :=
    hW.add (contDiff_const.sub (Real.smoothTransition.contDiff.comp hW))
  have hD : ∀ y, 0<D y := by
    intro y
    rcases eq_or_lt_of_le (hWn y) with h|h
    · simp [D,←h,Real.smoothTransition.zero_of_nonpos]
    · have h1 : Real.smoothTransition (W y)≤1 := Real.smoothTransition.le_one _
      unfold D
      linarith
  let AA := fun y => (D y)⁻¹ • G y
  have hAA : ContDiff ℝ ∞ AA := (hDc.inv (fun y => ne_of_gt (hD y))).smul hG
  have hGsupport : Function.support AA⊆⋃ x∈s, Metric.closedBall x.val (2*r x) := by
    intro y hy
    by_contra hno
    have hz : ∀ x∈s, b x y=0 := by
      intro x hx
      have hball : y∉Metric.closedBall x.val (2*r x) := fun hyx => hno (mem_iUnion₂.mpr ⟨x,hx,hyx⟩)
      have hnb : y∉Function.support (b x) := by
        rw [(b x).support_eq]
        exact fun h => hball (Metric.ball_subset_closedBall h)
      exact Function.notMem_support.mp hnb
    have hGy : G y=0 := by
      unfold G
      exact Finset.sum_eq_zero (fun x hx => by rw [hz x hx,zero_smul])
    exact hy (by simp [AA,hGy])
  have hcompact : IsCompact (⋃ x∈s, Metric.closedBall x.val (2*r x)) :=
    s.finite_toSet.isCompact_biUnion (fun x hx => isCompact_closedBall _ _)
  have hsupport : HasCompactSupport AA :=
    hcompact.of_isClosed_subset isClosed_closure (closure_minimal hGsupport hcompact.isClosed)
  refine ⟨AA,hAA,hsupport,?_⟩
  intro y hy
  have hD1 : D y=W y := by
    unfold D
    rw [Real.smoothTransition.one_of_one_le (hW1 y hy)]
    ring
  have hGy : G y=W y • f y := by
    unfold G W
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hby : b x y=0
    · simp [hby]
    · have hball : y∈Metric.ball x.val (b x).rOut := by
        rw [←(b x).support_eq]
        exact hby
      rw [heq x ⟨hy,hsub x (Metric.ball_subset_closedBall hball)⟩]
  have hWp : 0<W y := lt_of_lt_of_le zero_lt_one (hW1 y hy)
  unfold AA
  rw [hD1,hGy,smul_smul,inv_mul_cancel₀ (ne_of_gt hWp),one_smul]

theorem chartSprayOnAmbientDomain {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (z : Vec ι × Vec ι)
    (hy : z.1 ∈ C.Ydomain) (hq : C.Y z.1∈C.U) (hv : fderiv ℝ C.Y z.1 z.2 ≠ 0) :
    ContDiffAt ℝ ∞ (chartAmbientSprayExtension F C) z := by
  let q := C.Y z.1
  let v := fderiv ℝ C.Y z.1 z.2
  have hY := C.smoothY.contDiffAt (C.YdomainOpen.mem_nhds hy)
  have hX := C.smoothX.contDiffAt (C.openU.mem_nhds hq)
  have hS := actualCanonicalSpraySmooth F C q v hq hv
  have hqS : ContDiffAt ℝ ∞ (fun p : Vec ι × Vec ι => C.Y p.1) z :=
    hY.comp z contDiffAt_fst
  have hvS : ContDiffAt ℝ ∞ (fun p : Vec ι × Vec ι => fderiv ℝ C.Y p.1 p.2) z :=
    ((hY.fderiv_right (by simp)).comp z contDiffAt_fst).clm_apply contDiffAt_snd
  have hX1 := hX.fderiv_right (m := ∞) (by simp)
  have hX2 := hX1.fderiv_right (m := ∞) (by simp)
  unfold chartAmbientSprayExtension chartAmbientAcceleration
  exact contDiffAt_snd.prodMk
    ((((hX2.comp z hqS).clm_apply hvS).clm_apply hvS).add
      ((hX1.comp z hqS).clm_apply ((hS.comp z (hqS.prodMk hvS)).const_smul (-2:ℝ))))

theorem intrinsicAmbientFieldOpenLocal {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n)
    (z : Vec ι × Vec ι) (hz : z∈finslerUnitTangentLocus F) :
    ∃ A : (Vec ι × Vec ι) → Vec ι × Vec ι, ∀ᶠ w in nhds z,
      ContDiffAt ℝ ∞ A w ∧ ( w∈finslerUnitTangentLocus F →
        intrinsicAmbientField F hAtlas w=A w) := by
  obtain ⟨C,q,hq,hx⟩ := hAtlas z.1 hz.1
  have hc : z.1∈C.X '' C.U := ⟨q,hq,hx⟩
  refine ⟨chartAmbientSprayExtension F C, ?_⟩
  have ht := hc
  let q := C.Y z.1
  let v := fderiv ℝ C.Y z.1 z.2
  have hq : q∈C.U := chartInverseInDomain C _ ht
  have hbase : C.X q=z.1 := C.rightInverse _ ht
  have htan : Tangent (C.X q) z.2 := by rw [hbase]; exact hz.2.1
  have hne : z.2≠0 := by
    intro h
    have hunit := hz.2.2
    rw [h,F.zero _ hz.1] at hunit
    norm_num at hunit
  have hlift : fderiv ℝ C.X q v=z.2 := by
    change fderiv ℝ C.X q (fderiv ℝ C.Y z.1 z.2)=z.2
    rw [←hbase]
    exact chartDifferentialInverseOnTangent C q z.2 hq htan
  have hv : v≠0 := by intro h; rw [h,map_zero] at hlift; exact hne hlift.symm
  have hY := C.smoothY.contDiffAt (C.YdomainOpen.mem_nhds (C.imageInYdomain ht))
  have hqS : ContDiffAt ℝ ∞ (fun p : Vec ι × Vec ι => C.Y p.1) z :=
    hY.comp z contDiffAt_fst
  have hvS : ContDiffAt ℝ ∞ (fun p : Vec ι × Vec ι => fderiv ℝ C.Y p.1 p.2) z :=
    ((hY.fderiv_right (by simp)).comp z contDiffAt_fst).clm_apply contDiffAt_snd
  obtain ⟨W,hW,himage⟩ := C.relativelyOpen
  have hzw : z.1∈W := by rw [himage] at hc; exact hc.1
  filter_upwards [continuous_fst.continuousAt.eventually (hW.mem_nhds hzw),
    continuous_fst.continuousAt.eventually (C.YdomainOpen.mem_nhds (C.imageInYdomain ht)),
    hqS.continuousAt.eventually (C.openU.mem_nhds hq),
    hvS.continuousAt.eventually_ne hv] with w hw hy hqw hvw
  refine ⟨chartSprayOnAmbientDomain F C w hy hqw hvw, ?_⟩
  intro hwt
  exact intrinsicAmbientFieldOnChart F hAtlas C w hwt
    (by rw [himage]; exact ⟨hw,hwt.1⟩)

theorem actualSmoothAmbientUnitFieldExtension {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n) :
    ∃ A : (Vec ι × Vec ι) → Vec ι × Vec ι, ContDiff ℝ ∞ A ∧
      HasCompactSupport A ∧ EqOn (intrinsicAmbientField F hAtlas) A (finslerUnitTangentLocus F) :=
  smoothCompactExtensionOfOpenLocal _ (actualFinslerUnitTangentCompact F)
    _ (intrinsicAmbientFieldOpenLocal F hAtlas)

end
end HomogeneousRanders
