import HomogeneousRanders.SphereSimplyConnectedTopological
import Mathlib.Topology.Covering
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Covering-space topology for the no-return step

A compact Hausdorff source and Hausdorff target are used explicitly;
a local homeomorphism alone is not assumed to be a covering.
The topological argument is separated from the geodesic construction
of the actual compact source and endpoint map.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Topology unitInterval
open scoped ContinuousMap

section CompactCovering
variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {f : E → X}

/-- Local injectivity isolates every point of each true fibre. -/
theorem localHomeomorphFiberDiscrete (hf : IsLocalHomeomorph f) (x : X) :
    DiscreteTopology (f ⁻¹' ({x} : Set X)) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro a
  obtain ⟨U,hU,ha,hinj⟩ := hf.isLocallyInjective a.val
  have he : (Subtype.val : (f ⁻¹' ({x}:Set X)) → E) ⁻¹' U = {a} := by
    ext b
    simp only [mem_preimage,mem_singleton_iff]
    constructor
    · intro hb
      apply Subtype.ext
      exact hinj hb ha ((mem_singleton_iff.mp b.property).trans
        (mem_singleton_iff.mp a.property).symm)
    · rintro rfl
      exact ha
  rw [←he]
  exact hU.preimage continuous_subtype_val

theorem compactLocalHomeomorphFiberFinite [CompactSpace E] [T2Space X]
    (hf : IsLocalHomeomorph f) (x : X) :
    (f ⁻¹' ({x} : Set X)).Finite := by
  let S := f ⁻¹' ({x} : Set X)
  have hc : IsCompact S := (isClosed_singleton.preimage hf.continuous).isCompact
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hc
  letI : DiscreteTopology S := localHomeomorphFiberDiscrete hf x
  letI : Finite S := finite_of_compact_of_discrete
  exact Set.toFinite _

/-- A finite set of actual local sheets, made mutually disjoint by
Hausdorff separation, can be shrunk to one common open base
neighbourhood. Compactness rules out every unlisted sheet over it. -/
theorem compactLocalHomeomorphCovering [CompactSpace E] [T2Space E] [T2Space X]
    (hf : IsLocalHomeomorph f) :
    IsCoveringMap f := by
  classical
  intro x
  let F : Set E := f ⁻¹' ({x}:Set X)
  letI : DiscreteTopology F := localHomeomorphFiberDiscrete hf x
  have hF := compactLocalHomeomorphFiberFinite hf x
  letI : Finite F := hF.to_subtype
  obtain ⟨D,hD,hdisj⟩ := hF.t2_separation
  have hlocal : ∀ i : F, ∃ e : OpenPartialHomeomorph E X,
      i.val∈e.source ∧ f=e := fun i => hf i.val
  choose e he using hlocal
  let S : F → Set E := fun i => (e i).source ∩ D i.val
  have hSo : ∀ i, IsOpen (S i) := fun i => (e i).open_source.inter (hD i.val).2
  have hSi : ∀ i : F, i.val∈S i := fun i => ⟨(he i).1,(hD i.val).1⟩
  have hSinj : ∀ i, Set.InjOn f (S i) := by
    intro i a ha b hb hab
    apply (e i).injOn ha.1 hb.1
    simpa only [←(he i).2] using hab
  have hSdisj : Pairwise (Disjoint on S) := by
    intro i j hij
    have hneq : i.val≠j.val := fun h => hij (Subtype.ext h)
    exact (hdisj i.property j.property hneq).mono inter_subset_right inter_subset_right
  let W : Set X := (⋂ i : F, f '' S i) ∩ (f '' (⋃ i : F, S i)ᶜ)ᶜ
  have hWo : IsOpen W :=
    (isOpen_iInter_of_finite (fun i => hf.isOpenMap _ (hSo i))).inter
      (hf.continuous.isClosedMap _ (isOpen_iUnion hSo).isClosed_compl).isOpen_compl
  have hxW : x∈W := by
    constructor
    · exact mem_iInter.2 (fun i => ⟨i.val,hSi i,mem_singleton_iff.mp i.property⟩)
    · rintro ⟨a,ha,hfa⟩
      let i : F := ⟨a,mem_singleton_iff.mpr hfa⟩
      exact ha (mem_iUnion.2 ⟨i,hSi i⟩)
  have hsheet : ∀ a : f ⁻¹' W, ∃! i : F, a.val∈S i := by
    intro a
    have hcov : a.val∈⋃ i, S i := by
      by_contra ha
      exact a.property.2 ⟨a.val,ha,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.1 hcov
    refine ⟨i,hi,?_⟩
    intro j hj
    by_contra hn
    exact Set.disjoint_left.mp (hSdisj hn) hj hi
  let index : (f ⁻¹' W) → F := fun a => Classical.choose (hsheet a)
  have hindex : ∀ a, a.val∈S (index a) := fun a =>
    (Classical.choose_spec (hsheet a)).1
  have hindexUnique : ∀ (a : f ⁻¹' W) (i : F), a.val∈S i → i=index a :=
    fun a i h => (Classical.choose_spec (hsheet a)).2 i h
  let back : W × F → E := fun w => (e w.2).symm w.1.val
  have hback : ∀ w : W × F, back w∈S w.2 ∧ f (back w)=w.1.val := by
    intro w
    obtain ⟨a,ha,hfa⟩ := mem_iInter.mp w.1.property.1 w.2
    have heq : (e w.2) a=w.1.val := by
      simpa only [←(he w.2).2] using hfa
    have hb : back w=a := by
      change (e w.2).symm w.1.val=a
      rw [←heq]
      exact (e w.2).left_inv ha.1
    rw [hb]
    exact ⟨ha,hfa⟩
  let Fwd : (f ⁻¹' W) → W × F := fun a => (⟨f a.val,a.property⟩,index a)
  let Inv : W × F → (f ⁻¹' W) := fun w =>
    ⟨back w, by change f (back w)∈W; rw [(hback w).2]; exact w.1.property⟩
  have hindexCont : Continuous index := by
    apply continuous_discrete_rng.mpr
    intro i
    have hid : index ⁻¹' {i} = (Subtype.val : (f ⁻¹' W) → E) ⁻¹' S i := by
      ext a
      simp only [mem_preimage,mem_singleton_iff]
      constructor
      · intro h
        rw [←h]
        exact hindex a
      · intro h
        exact (hindexUnique a i h).symm
    rw [hid]
    exact (hSo i).preimage continuous_subtype_val
  have hbackCont : Continuous back := by
    apply continuous_prod_of_discrete_right.mpr
    intro i
    change Continuous (fun w : W => (e i).symm w.val)
    apply (e i).continuousOn_invFun.comp_continuous continuous_subtype_val
    intro w
    obtain ⟨a,ha,hfa⟩ := mem_iInter.mp w.property.1 i
    have heq : (e i) a=w.val := by
      simpa only [←(he i).2] using hfa
    exact heq ▸ (e i).map_source ha.1
  let H : (f ⁻¹' W) ≃ₜ W × F :=
    { toFun := Fwd
      invFun := Inv
      left_inv := fun a => by
        apply Subtype.ext
        change back (Fwd a)=a.val
        apply hSinj (index a) (hback (Fwd a)).1 (hindex a)
        exact (hback (Fwd a)).2
      right_inv := fun w => by
        apply Prod.ext
        · apply Subtype.ext
          exact (hback w).2
        · change index (Inv w)=w.2
          exact (hindexUnique (Inv w) w.2 (hback w).1).symm
      continuous_toFun := (hf.continuous.comp continuous_subtype_val).subtype_mk
        (fun a : f ⁻¹' W => a.property) |>.prodMk hindexCont
      continuous_invFun := hbackCont.subtype_mk _ }
  exact ⟨inferInstance,W,hxW,hWo,hWo.preimage hf.continuous,H,fun _ => rfl⟩

end CompactCovering

section PathLifting
variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {f : E → X}

abbrev CoverFiber (f : E → X) (x : X) := f ⁻¹' ({x} : Set X)

/-- The concrete evenly covered neighbourhood supplied by a covering. -/
structure CoverChart (f : E → X) (x : X) where
  U : Set X
  memU : x∈U
  openU : IsOpen U
  openPreimage : IsOpen (f ⁻¹' U)
  homeo : (f ⁻¹' U) ≃ₜ U × CoverFiber f x
  proj_eq : ∀ a, (homeo a).1.val=f a.val

theorem coverChartNonempty (hf : IsCoveringMap f) (x : X) :
    Nonempty (CoverChart f x) := by
  obtain ⟨_,U,hx,hU,hP,H,hH⟩ := hf x
  exact ⟨⟨U,hx,hU,hP,H,hH⟩⟩

def coverChart (hf : IsCoveringMap f) (x : X) : CoverChart f x :=
  Classical.choice (coverChartNonempty hf x)

structure CoverPathLift {x y : X} (f : E → X) (p : Path x y) (a : E) where
  endpoint : E
  path : Path a endpoint
  over : ∀ t, f (path t)=p t

theorem coverPathLiftEndpoint {x y : X} {p : Path x y} {a : E}
    (L : CoverPathLift f p a) : f L.endpoint=y := by
  simpa using L.over 1

/-- Direct local lift: hold fixed precisely the actual sheet occupied
by the start point, and apply the inverse of the covering chart. -/
def coverLiftInside {x y w : X} (C : CoverChart f w)
    (p : Path x y) (a : E) (ha : f a=x) (hp : ∀ t,p t∈C.U) :
    CoverPathLift f p a := by
  let aU : f ⁻¹' C.U := ⟨a,by change f a∈C.U; rw [ha]; simpa using hp 0⟩
  let i := (C.homeo aU).2
  let g : I → E := fun t => (C.homeo.symm (⟨p t,hp t⟩,i)).val
  have hcont : Continuous g := continuous_subtype_val.comp
    (C.homeo.symm.continuous.comp ((p.continuous.subtype_mk _).prodMk continuous_const))
  have hstart : g 0=a := by
    have hfirst : (⟨p 0,hp 0⟩ : C.U) = (C.homeo aU).1 := by
      apply Subtype.ext
      change p 0 = _
      rw [C.proj_eq]
      exact p.source.trans ha.symm
    change (C.homeo.symm (⟨p 0,hp 0⟩,i)).val=a
    rw [hfirst]
    change (C.homeo.symm (C.homeo aU)).val=a
    rw [C.homeo.symm_apply_apply]
  refine ⟨g 1,⟨⟨g,hcont⟩,hstart,rfl⟩,?_⟩
  intro t
  change f (C.homeo.symm (⟨p t,hp t⟩,i)).val=p t
  rw [←C.proj_eq,C.homeo.apply_symm_apply]

def coverLiftConcat {x y z : X} {p : Path x y} {q : Path y z} {a : E}
    (L : CoverPathLift f p a) (M : CoverPathLift f q L.endpoint) :
    CoverPathLift f (p.trans q) a where
  endpoint := M.endpoint
  path := L.path.trans M.path
  over t := by
    simp only [Path.trans_apply]
    split_ifs
    · exact L.over _
    · exact M.over _

def coverLiftCast {x y x' y' : X} {p : Path x y} {a : E}
    (L : CoverPathLift f p a) (hx : x'=x) (hy : y'=y) :
    CoverPathLift f (p.cast hx hy) a where
  endpoint := L.endpoint
  path := L.path
  over t := L.over t

/-- All paths (not just smooth ones) have a genuine lift through the
given start point. A Lebesgue number for the preimages of the actual
covering charts makes the two-half induction finite. -/
theorem coveringPathLiftExists (hf : IsCoveringMap f)
    {x y : X} (p : Path x y) (a : E) (ha : f a=x) :
    Nonempty (CoverPathLift f p a) := by
  classical
  let C : X → Set ℝ := fun w => p.extend ⁻¹' (coverChart hf w).U
  have hCo : ∀ w, IsOpen (C w) := fun w =>
    (coverChart hf w).openU.preimage p.continuous_extend
  have hCc : (Set.Icc (0:ℝ) 1) ⊆ ⋃ w, C w := by
    intro t _
    exact mem_iUnion.2 ⟨p.extend t,(coverChart hf (p.extend t)).memU⟩
  obtain ⟨δ,hδ,hLeb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hCo hCc
  have hsmall : ∀ (l r : ℝ), l∈Set.Icc (0:ℝ) 1 → l≤r → r-l<δ →
      ∀ e₀ : E, f e₀=p.extend l →
        Nonempty (CoverPathLift f (topologicalSubpath p l r) e₀) := by
    intro l r hl hlr hlen e₀ he₀
    obtain ⟨w,hw⟩ := hLeb l hl
    refine ⟨coverLiftInside (coverChart hf w) _ e₀ he₀ ?_⟩
    intro t
    apply hw
    change l+(r-l)*(t:ℝ)∈Metric.ball l δ
    rw [Metric.mem_ball,Real.dist_eq]
    have hnn : 0≤(r-l)*(t:ℝ) := mul_nonneg (sub_nonneg.mpr hlr) t.property.1
    rw [add_sub_cancel_left,abs_of_nonneg hnn]
    nlinarith [mul_nonneg (sub_nonneg.mpr hlr) (sub_nonneg.mpr t.property.2)]
  have hind : ∀ (k : ℕ) (l r : ℝ), l∈Set.Icc (0:ℝ) 1 →
      r∈Set.Icc (0:ℝ) 1 → l≤r → r-l<δ*((k:ℝ)+1) →
      ∀ e₀ : E, f e₀=p.extend l →
        Nonempty (CoverPathLift f (topologicalSubpath p l r) e₀) := by
    intro k
    induction k with
    | zero =>
        intro l r hl hr hlr hlen e₀ he₀
        exact hsmall l r hl hlr (by simpa using hlen) e₀ he₀
    | succ k ih =>
        intro l r hl hr hlr hlen e₀ he₀
        let m := (l+r)/2
        have hlm : l≤m := by dsimp [m]; linarith
        have hmr : m≤r := by dsimp [m]; linarith
        have hm : m∈Set.Icc (0:ℝ) 1 := ⟨hl.1.trans hlm,hmr.trans hr.2⟩
        have hkδ : 0≤δ*(k:ℝ) := mul_nonneg hδ.le (by positivity)
        have h₁ : m-l<δ*((k:ℝ)+1) := by
          push_cast at hlen
          dsimp [m]
          nlinarith
        have h₂ : r-m<δ*((k:ℝ)+1) := by
          push_cast at hlen
          dsimp [m]
          nlinarith
        obtain ⟨L⟩ := ih l m hl hm hlm h₁ e₀ he₀
        obtain ⟨M⟩ := ih m r hm hr hmr h₂ L.endpoint (coverPathLiftEndpoint L)
        have H := coverLiftConcat L M
        have hs : (topologicalSubpath p l m).trans (topologicalSubpath p m r) =
            topologicalSubpath p l r := topologicalSubpathMidpoint p l r
        exact hs ▸ Nonempty.intro H
  obtain ⟨k,hk⟩ := exists_nat_gt (1/δ)
  have hbound : (1:ℝ)-0<δ*((k:ℝ)+1) := by
    have ht : (1:ℝ)<(k:ℝ)*δ := (div_lt_iff₀ hδ).mp hk
    nlinarith
  obtain ⟨L⟩ := hind k 0 1 (by norm_num) (by norm_num) (by norm_num) hbound a
    (ha.trans p.extend_zero.symm)
  have H := coverLiftCast L p.extend_zero.symm p.extend_one.symm
  exact topologicalSubpathWhole p ▸ Nonempty.intro H

/-- Uniqueness uses the v4.24 actual covering-map separation theorem,
applied to the preconnected unit interval, not an assumed uniqueness
condition on a lift. -/
theorem coveringPathLiftUnique (hf : IsCoveringMap f)
    {x y : X} {p : Path x y} {a : E}
    (L M : CoverPathLift f p a) :
    (L.path : I → E) = (M.path : I → E) := by
  apply hf.eq_of_comp_eq L.path.continuous M.path.continuous _ 0
  · simp
  · funext t
    exact (L.over t).trans (M.over t).symm

theorem coveringPathLiftUniqueEndpoint (hf : IsCoveringMap f)
    {x y : X} {p : Path x y} {a : E} (L M : CoverPathLift f p a) :
    L.endpoint=M.endpoint := by
  have h := congrFun (coveringPathLiftUnique hf L M) 1
  simpa using h

def coveringChosenLift (hf : IsCoveringMap f) {x y : X}
    (p : Path x y) (a : CoverFiber f x) : CoverPathLift f p a.val :=
  Classical.choice (coveringPathLiftExists hf p a.val (mem_singleton_iff.mp a.property))

/-- Transport between the actual fibres, by the uniquely determined
endpoint of the actual lifted path. -/
def coveringTransport (hf : IsCoveringMap f) {x y : X}
    (p : Path x y) : CoverFiber f x → CoverFiber f y :=
  fun a => ⟨(coveringChosenLift hf p a).endpoint,
    mem_singleton_iff.mpr (coverPathLiftEndpoint _)⟩

theorem coveringTransportFromLift (hf : IsCoveringMap f) {x y : X}
    (p : Path x y) (a : CoverFiber f x) (L : CoverPathLift f p a.val) :
    (coveringTransport hf p a).val = L.endpoint :=
  coveringPathLiftUniqueEndpoint hf (coveringChosenLift hf p a) L

theorem coveringTransportRefl (hf : IsCoveringMap f) (x : X)
    (a : CoverFiber f x) : coveringTransport hf (Path.refl x) a=a := by
  apply Subtype.ext
  let L : CoverPathLift f (Path.refl x) a.val :=
    ⟨a.val,Path.refl a.val,fun _ => mem_singleton_iff.mp a.property⟩
  exact coveringTransportFromLift hf (Path.refl x) a L

theorem coveringTransportTrans (hf : IsCoveringMap f) {x y z : X}
    (p : Path x y) (q : Path y z) (a : CoverFiber f x) :
    coveringTransport hf (p.trans q) a =
      coveringTransport hf q (coveringTransport hf p a) := by
  apply Subtype.ext
  let L := coveringChosenLift hf p a
  let M := coveringChosenLift hf q (coveringTransport hf p a)
  exact coveringTransportFromLift hf (p.trans q) a (coverLiftConcat L M)

theorem coveringTransportCast (hf : IsCoveringMap f) {x y x' y' : X}
    (p : Path x y) (hx : x'=x) (hy : y'=y)
    (a : CoverFiber f x') :
    (coveringTransport hf (p.cast hx hy) a).val =
      (coveringTransport hf p (⟨a.val,by
        exact mem_singleton_iff.mpr ((mem_singleton_iff.mp a.property).trans hx)
        ⟩ : CoverFiber f x)).val := by
  subst x'
  subst y'
  rfl


/-- A sheet label at the specified actual point of its base. -/
def coverChartLabel {w x : X} (C : CoverChart f w) (hx : x∈C.U)
    (a : CoverFiber f x) : CoverFiber f w :=
  (C.homeo ⟨a.val,by change f a.val ∈ C.U; rw [mem_singleton_iff.mp a.property]; exact hx⟩).2

theorem coverChartLabelInjective {w x : X} (C : CoverChart f w)
    (hx : x∈C.U) : Injective (coverChartLabel C hx) := by
  intro a b hab
  let aU : f ⁻¹' C.U := ⟨a.val,by change f a.val ∈ C.U; rw [mem_singleton_iff.mp a.property]; exact hx⟩
  let bU : f ⁻¹' C.U := ⟨b.val,by change f b.val ∈ C.U; rw [mem_singleton_iff.mp b.property]; exact hx⟩
  have hm : C.homeo aU = C.homeo bU := by
    apply Prod.ext
    · apply Subtype.ext
      rw [C.proj_eq,C.proj_eq]
      exact (mem_singleton_iff.mp a.property).trans (mem_singleton_iff.mp b.property).symm
    · exact hab
  exact Subtype.ext (congrArg (fun z : f ⁻¹' C.U => z.val) (C.homeo.injective hm))

/-- Transport along a path entirely in one chart preserves its
sheet label: the label composed with the actual lifted path is a
continuous map from a preconnected interval into a discrete fibre. -/
theorem coveringTransportLabel (hf : IsCoveringMap f) {w x y : X}
    (C : CoverChart f w) (p : Path x y) (hx : x∈C.U) (hy : y∈C.U)
    (hp : ∀ t,p t∈C.U) (a : CoverFiber f x) :
    coverChartLabel C hy (coveringTransport hf p a) = coverChartLabel C hx a := by
  letI : DiscreteTopology (CoverFiber f w) := (hf w).1
  let L := coveringChosenLift hf p a
  let g : I → (f ⁻¹' C.U) := fun t => ⟨L.path t, by change f (L.path t) ∈ C.U; rw [L.over t]; exact hp t⟩
  let k : I → CoverFiber f w := fun t => (C.homeo (g t)).2
  have hg : Continuous g := L.path.continuous.subtype_mk _
  have hk : Continuous k := continuous_snd.comp (C.homeo.continuous.comp hg)
  have h : k 1=k 0 :=
    PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) hk
  have h₁ : k 1=coverChartLabel C hy (coveringTransport hf p a) := by
    unfold k coverChartLabel
    apply congrArg (fun v : f ⁻¹' C.U => (C.homeo v).2)
    apply Subtype.ext
    exact L.path.target
  have h₀ : k 0=coverChartLabel C hx a := by
    unfold k coverChartLabel
    apply congrArg (fun v : f ⁻¹' C.U => (C.homeo v).2)
    apply Subtype.ext
    exact L.path.source
  exact h₁.symm.trans (h.trans h₀)

end PathLifting

section RectangleTransport
variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {f : E → X}

/-- The two genuine axis restrictions of a continuous square map. -/
def coverHorizontal (g : ℝ×ℝ → X) (hg : Continuous g) (s l r : ℝ) :
    Path (g (s,l)) (g (s,r)) where
  toFun t := g (s,l+(r-l)*(t:ℝ))
  continuous_toFun := hg.comp (by fun_prop)
  source' := by simp
  target' := by
    change g (s,l+(r-l)*1)=g (s,r)
    congr 2; ring

def coverVertical (g : ℝ×ℝ → X) (hg : Continuous g) (t l r : ℝ) :
    Path (g (l,t)) (g (r,t)) where
  toFun u := g (l+(r-l)*(u:ℝ),t)
  continuous_toFun := hg.comp (by fun_prop)
  source' := by simp
  target' := by
    change g (l+(r-l)*1,t)=g (r,t)
    congr 2; ring

theorem coverHorizontalMidpoint (g : ℝ×ℝ → X) (hg : Continuous g) (s l r : ℝ) :
    (coverHorizontal g hg s l ((l+r)/2)).trans
      (coverHorizontal g hg s ((l+r)/2) r) = coverHorizontal g hg s l r := by
  ext u
  rw [Path.trans_apply]
  split_ifs
  · change g (s,l+((l+r)/2-l)*(2*(u:ℝ)))=g (s,l+(r-l)*(u:ℝ))
    congr 2; ring
  · change g (s,(l+r)/2+(r-(l+r)/2)*(2*(u:ℝ)-1))=g (s,l+(r-l)*(u:ℝ))
    congr 2; ring

theorem coverVerticalMidpoint (g : ℝ×ℝ → X) (hg : Continuous g) (t l r : ℝ) :
    (coverVertical g hg t l ((l+r)/2)).trans
      (coverVertical g hg t ((l+r)/2) r) = coverVertical g hg t l r := by
  ext u
  rw [Path.trans_apply]
  split_ifs
  · change g (l+((l+r)/2-l)*(2*(u:ℝ)),t)=g (l+(r-l)*(u:ℝ),t)
    congr 2; ring
  · change g ((l+r)/2+(r-(l+r)/2)*(2*(u:ℝ)-1),t)=g (l+(r-l)*(u:ℝ),t)
    congr 2; ring

theorem coverAffineInterval (l r : ℝ) (hlr : l≤r) (u : I) :
    l+(r-l)*(u:ℝ)∈Set.Icc l r := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hlr) u.property.1]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hlr) (sub_nonneg.mpr u.property.2)]

/-- The actual four transports round a rectangle commute. This is
a proposition about the true lifts, not an assumed flatness relation. -/
def CoverRectangleCommutes (hf : IsCoveringMap f) (g : ℝ×ℝ → X)
    (hg : Continuous g) (s₀ s₁ t₀ t₁ : ℝ) : Prop :=
  ∀ a : CoverFiber f (g (s₀,t₀)),
    coveringTransport hf (coverVertical g hg t₁ s₀ s₁)
      (coveringTransport hf (coverHorizontal g hg s₀ t₀ t₁) a) =
    coveringTransport hf (coverHorizontal g hg s₁ t₀ t₁)
      (coveringTransport hf (coverVertical g hg t₀ s₀ s₁) a)

theorem coverRectangleInside (hf : IsCoveringMap f) (g : ℝ×ℝ → X)
    (hg : Continuous g) {w : X} (C : CoverChart f w)
    (s₀ s₁ t₀ t₁ : ℝ) (hs : s₀≤s₁) (ht : t₀≤t₁)
    (hbox : ∀ s∈Set.Icc s₀ s₁, ∀ t∈Set.Icc t₀ t₁, g (s,t)∈C.U) :
    CoverRectangleCommutes hf g hg s₀ s₁ t₀ t₁ := by
  intro a
  have h00 := hbox s₀ ⟨le_rfl,hs⟩ t₀ ⟨le_rfl,ht⟩
  have h01 := hbox s₀ ⟨le_rfl,hs⟩ t₁ ⟨ht,le_rfl⟩
  have h10 := hbox s₁ ⟨hs,le_rfl⟩ t₀ ⟨le_rfl,ht⟩
  have h11 := hbox s₁ ⟨hs,le_rfl⟩ t₁ ⟨ht,le_rfl⟩
  have hpB : ∀ u, coverHorizontal g hg s₀ t₀ t₁ u∈C.U :=
    fun u => hbox s₀ ⟨le_rfl,hs⟩ _ (coverAffineInterval t₀ t₁ ht u)
  have hpT : ∀ u, coverHorizontal g hg s₁ t₀ t₁ u∈C.U :=
    fun u => hbox s₁ ⟨hs,le_rfl⟩ _ (coverAffineInterval t₀ t₁ ht u)
  have hpL : ∀ u, coverVertical g hg t₀ s₀ s₁ u∈C.U :=
    fun u => hbox _ (coverAffineInterval s₀ s₁ hs u) t₀ ⟨le_rfl,ht⟩
  have hpR : ∀ u, coverVertical g hg t₁ s₀ s₁ u∈C.U :=
    fun u => hbox _ (coverAffineInterval s₀ s₁ hs u) t₁ ⟨ht,le_rfl⟩
  apply coverChartLabelInjective C h11
  have hB := coveringTransportLabel hf C _ h00 h01 hpB a
  have hR := coveringTransportLabel hf C _ h01 h11 hpR
    (coveringTransport hf (coverHorizontal g hg s₀ t₀ t₁) a)
  have hL := coveringTransportLabel hf C _ h00 h10 hpL a
  have hT := coveringTransportLabel hf C _ h10 h11 hpT
    (coveringTransport hf (coverVertical g hg t₀ s₀ s₁) a)
  exact hR.trans (hB.trans (hL.symm.trans hT.symm))

theorem coverRectangleJoinHorizontal (hf : IsCoveringMap f) (g : ℝ×ℝ → X)
    (hg : Continuous g) (s₀ s₁ t₀ t₁ : ℝ)
    (hL : CoverRectangleCommutes hf g hg s₀ s₁ t₀ ((t₀+t₁)/2))
    (hR : CoverRectangleCommutes hf g hg s₀ s₁ ((t₀+t₁)/2) t₁) :
    CoverRectangleCommutes hf g hg s₀ s₁ t₀ t₁ := by
  intro a
  rw [←coverHorizontalMidpoint g hg s₀ t₀ t₁,
    ←coverHorizontalMidpoint g hg s₁ t₀ t₁]
  simp only [coveringTransportTrans]
  rw [hR,hL]

theorem coverRectangleJoinVertical (hf : IsCoveringMap f) (g : ℝ×ℝ → X)
    (hg : Continuous g) (s₀ s₁ t₀ t₁ : ℝ)
    (hB : CoverRectangleCommutes hf g hg s₀ ((s₀+s₁)/2) t₀ t₁)
    (hT : CoverRectangleCommutes hf g hg ((s₀+s₁)/2) s₁ t₀ t₁) :
    CoverRectangleCommutes hf g hg s₀ s₁ t₀ t₁ := by
  intro a
  rw [←coverVerticalMidpoint g hg t₁ s₀ s₁,
    ←coverVerticalMidpoint g hg t₀ s₀ s₁]
  simp only [coveringTransportTrans]
  rw [hB,hT]

/-- The Lebesgue number of the preimages of the actual evenly covered
charts on the compact square supplies a finite rectangle induction.
Every small rectangle commutes by its one genuine chart. Midpoint
concatenation glues horizontal and vertical pairs without assuming a
global homotopy-lifting theorem. -/
theorem coveringRectangleTransport (hf : IsCoveringMap f) (g : ℝ×ℝ → X)
    (hg : Continuous g) :
    CoverRectangleCommutes hf g hg 0 1 0 1 := by
  classical
  let Q := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1
  let B : X → Set (ℝ×ℝ) := fun x => g ⁻¹' (coverChart hf x).U
  have hQo : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hBo : ∀ x, IsOpen (B x) := fun x => (coverChart hf x).openU.preimage hg
  have hBc : Q ⊆ ⋃ x, B x := by
    intro z _
    exact mem_iUnion.2 ⟨g z,(coverChart hf (g z)).memU⟩
  obtain ⟨δ,hδ,hLeb⟩ := lebesgue_number_lemma_of_metric hQo hBo hBc
  have hsmall : ∀ s₀ s₁ t₀ t₁ : ℝ,
      s₀∈Set.Icc (0:ℝ) 1 → t₀∈Set.Icc (0:ℝ) 1 →
      s₀≤s₁ → t₀≤t₁ → s₁-s₀<δ → t₁-t₀<δ →
      CoverRectangleCommutes hf g hg s₀ s₁ t₀ t₁ := by
    intro s₀ s₁ t₀ t₁ hs₀ ht₀ hs ht hds hdt
    obtain ⟨w,hw⟩ := hLeb (s₀,t₀) ⟨hs₀,ht₀⟩
    apply coverRectangleInside hf g hg (coverChart hf w) _ _ _ _ hs ht
    intro s hss t htt
    apply hw
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    simp only
    rw [abs_of_nonneg (sub_nonneg.mpr hss.1),abs_of_nonneg (sub_nonneg.mpr htt.1)]
    exact max_lt (by linarith [hss.2]) (by linarith [htt.2])
  have hind : ∀ (k : ℕ) (s₀ s₁ t₀ t₁ : ℝ),
      s₀∈Set.Icc (0:ℝ) 1 → s₁∈Set.Icc (0:ℝ) 1 →
      t₀∈Set.Icc (0:ℝ) 1 → t₁∈Set.Icc (0:ℝ) 1 →
      s₀≤s₁ → t₀≤t₁ → s₁-s₀<δ*((k:ℝ)+1) → t₁-t₀<δ*((k:ℝ)+1) →
      CoverRectangleCommutes hf g hg s₀ s₁ t₀ t₁ := by
    intro k
    induction k with
    | zero =>
        intro s₀ s₁ t₀ t₁ hs₀ hs₁ ht₀ ht₁ hs ht hds hdt
        exact hsmall s₀ s₁ t₀ t₁ hs₀ ht₀ hs ht (by simpa using hds) (by simpa using hdt)
    | succ k ih =>
        intro s₀ s₁ t₀ t₁ hs₀ hs₁ ht₀ ht₁ hs ht hds hdt
        let sm := (s₀+s₁)/2
        let tm := (t₀+t₁)/2
        have hsm₀ : s₀≤sm := by dsimp [sm]; linarith
        have hsm₁ : sm≤s₁ := by dsimp [sm]; linarith
        have htm₀ : t₀≤tm := by dsimp [tm]; linarith
        have htm₁ : tm≤t₁ := by dsimp [tm]; linarith
        have hsm : sm∈Set.Icc (0:ℝ) 1 := ⟨hs₀.1.trans hsm₀,hsm₁.trans hs₁.2⟩
        have htm : tm∈Set.Icc (0:ℝ) 1 := ⟨ht₀.1.trans htm₀,htm₁.trans ht₁.2⟩
        have hkδ : 0≤δ*(k:ℝ) := mul_nonneg hδ.le (by positivity)
        have hd₀ : sm-s₀<δ*((k:ℝ)+1) := by push_cast at hds; dsimp [sm]; nlinarith
        have hd₁ : s₁-sm<δ*((k:ℝ)+1) := by push_cast at hds; dsimp [sm]; nlinarith
        have he₀ : tm-t₀<δ*((k:ℝ)+1) := by push_cast at hdt; dsimp [tm]; nlinarith
        have he₁ : t₁-tm<δ*((k:ℝ)+1) := by push_cast at hdt; dsimp [tm]; nlinarith
        have hBL := ih s₀ sm t₀ tm hs₀ hsm ht₀ htm hsm₀ htm₀ hd₀ he₀
        have hBR := ih s₀ sm tm t₁ hs₀ hsm htm ht₁ hsm₀ htm₁ hd₀ he₁
        have hTL := ih sm s₁ t₀ tm hsm hs₁ ht₀ htm hsm₁ htm₀ hd₁ he₀
        have hTR := ih sm s₁ tm t₁ hsm hs₁ htm ht₁ hsm₁ htm₁ hd₁ he₁
        exact coverRectangleJoinVertical hf g hg s₀ s₁ t₀ t₁
          (coverRectangleJoinHorizontal hf g hg s₀ sm t₀ t₁ hBL hBR)
          (coverRectangleJoinHorizontal hf g hg sm s₁ t₀ t₁ hTL hTR)
  obtain ⟨k,hk⟩ := exists_nat_gt (1/δ)
  have hbound : (1:ℝ)-0<δ*((k:ℝ)+1) := by
    have ht := (div_lt_iff₀ hδ).mp hk
    nlinarith
  exact hind k 0 1 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hbound hbound

end RectangleTransport

section NoReturn
variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {f : E → X}

/-- Equality of the actual pointwise paths gives equality of the
transport endpoints, even with different propositional endpoint
casts in their dependent types. -/
theorem coveringTransportCompare (hf : IsCoveringMap f)
    {x y x' y' : X} (p : Path x y) (q : Path x' y')
    (a : CoverFiber f x) (b : CoverFiber f x')
    (hpq : ∀ t,p t=q t) (hab : a.val=b.val) :
    (coveringTransport hf p a).val=(coveringTransport hf q b).val := by
  have hx : x=x' := by simpa using hpq 0
  have hy : y=y' := by simpa using hpq 1
  subst x'
  subst y'
  have he : p=q := Path.ext (funext hpq)
  subst q
  have ha : a=b := Subtype.ext hab
  subst b
  rfl

/-- The clamped extension of a genuine endpoint-fixed homotopy to
the plane, so the established compact rectangle argument applies
with the exact horizontal and vertical boundary paths. -/
def coverHomotopyExtension {x y : X} {p q : Path x y} (H : p.Homotopy q) :
    ℝ×ℝ → X := fun z =>
  H (projIcc (0:ℝ) 1 zero_le_one z.1,projIcc (0:ℝ) 1 zero_le_one z.2)

theorem coverHomotopyExtensionContinuous {x y : X} {p q : Path x y}
    (H : p.Homotopy q) : Continuous (coverHomotopyExtension H) := by
  exact H.toHomotopy.continuous.comp
    ((continuous_projIcc.comp continuous_fst).prodMk
      (continuous_projIcc.comp continuous_snd))

theorem coverHomotopyBottom {x y : X} {p q : Path x y} (H : p.Homotopy q) :
    ∀ t, coverHorizontal (coverHomotopyExtension H)
      (coverHomotopyExtensionContinuous H) 0 0 1 t=p t := by
  intro t
  change H (projIcc (0:ℝ) 1 zero_le_one 0,
    projIcc (0:ℝ) 1 zero_le_one (0+(1-0)*(t:ℝ)))=p t
  have h₀ : projIcc (0:ℝ) 1 zero_le_one 0=(0:I) := by
    exact projIcc_val zero_le_one (0:I)
  rw [h₀,sub_zero,one_mul,zero_add,projIcc_val]
  exact H.toHomotopy.map_zero_left t

theorem coverHomotopyTop {x y : X} {p q : Path x y} (H : p.Homotopy q) :
    ∀ t, coverHorizontal (coverHomotopyExtension H)
      (coverHomotopyExtensionContinuous H) 1 0 1 t=q t := by
  intro t
  change H (projIcc (0:ℝ) 1 zero_le_one 1,
    projIcc (0:ℝ) 1 zero_le_one (0+(1-0)*(t:ℝ)))=q t
  have h₁ : projIcc (0:ℝ) 1 zero_le_one 1=(1:I) := by
    exact projIcc_val zero_le_one (1:I)
  rw [h₁,sub_zero,one_mul,zero_add,projIcc_val]
  exact H.toHomotopy.map_one_left t

theorem coverHomotopyLeft {x y : X} {p q : Path x y} (H : p.Homotopy q) :
    ∀ t, coverVertical (coverHomotopyExtension H)
      (coverHomotopyExtensionContinuous H) 0 0 1 t=Path.refl x t := by
  intro t
  change H (projIcc (0:ℝ) 1 zero_le_one (0+(1-0)*(t:ℝ)),
    projIcc (0:ℝ) 1 zero_le_one 0)=x
  have h₀ : projIcc (0:ℝ) 1 zero_le_one 0=(0:I) := by
    exact projIcc_val zero_le_one (0:I)
  rw [h₀,sub_zero,one_mul,zero_add,projIcc_val]
  exact H.source t

theorem coverHomotopyRight {x y : X} {p q : Path x y} (H : p.Homotopy q) :
    ∀ t, coverVertical (coverHomotopyExtension H)
      (coverHomotopyExtensionContinuous H) 1 0 1 t=Path.refl y t := by
  intro t
  change H (projIcc (0:ℝ) 1 zero_le_one (0+(1-0)*(t:ℝ)),
    projIcc (0:ℝ) 1 zero_le_one 1)=y
  have h₁ : projIcc (0:ℝ) 1 zero_le_one 1=(1:I) := by
    exact projIcc_val zero_le_one (1:I)
  rw [h₁,sub_zero,one_mul,zero_add,projIcc_val]
  exact H.target t

/-- Homotopic paths have equal transport, proved by the finite
rectangle construction and the endpoint-relative boundary. -/
theorem coveringTransportHomotopic (hf : IsCoveringMap f)
    {x y : X} {p q : Path x y} (h : p.Homotopic q) (a : CoverFiber f x) :
    coveringTransport hf p a=coveringTransport hf q a := by
  obtain ⟨H⟩ := h
  let G := coverHomotopyExtension H
  let hG := coverHomotopyExtensionContinuous H
  let bottom := coverHorizontal G hG 0 0 1
  let top := coverHorizontal G hG 1 0 1
  let left := coverVertical G hG 0 0 1
  let right := coverVertical G hG 1 0 1
  have hB : ∀ t,bottom t=p t := coverHomotopyBottom H
  have hT : ∀ t,top t=q t := coverHomotopyTop H
  have hL : ∀ t,left t=Path.refl x t := coverHomotopyLeft H
  have hR : ∀ t,right t=Path.refl y t := coverHomotopyRight H
  have h00 : G (0,0)=x := by simpa using hB 0
  let aG : CoverFiber f (G (0,0)) :=
    ⟨a.val,mem_singleton_iff.mpr ((mem_singleton_iff.mp a.property).trans h00.symm)⟩
  let bG := coveringTransport hf bottom aG
  let lG := coveringTransport hf left aG
  have hb : bG.val=(coveringTransport hf p a).val :=
    coveringTransportCompare hf bottom p aG a hB rfl
  have hl : lG.val=a.val := by
    change (coveringTransport hf left aG).val=a.val
    rw [coveringTransportCompare hf left (Path.refl x) aG a hL rfl]
    rw [coveringTransportRefl]
  have hr : (coveringTransport hf right bG).val=(coveringTransport hf p a).val := by
    rw [coveringTransportCompare hf right (Path.refl y) bG (coveringTransport hf p a) hR hb]
    rw [coveringTransportRefl]
  have ht : (coveringTransport hf top lG).val=(coveringTransport hf q a).val :=
    coveringTransportCompare hf top q lG a hT hl
  have hrect : coveringTransport hf right bG=coveringTransport hf top lG :=
    coveringRectangleTransport hf G hG aG
  exact Subtype.ext (hr.symm.trans ((congrArg Subtype.val hrect).trans ht))

/-- A genuine covering of a simply connected target by a path-connected
space has at most one point in every fibre. -/
theorem coveringSimplyConnectedInjective [PathConnectedSpace E] [SimplyConnectedSpace X]
    (hf : IsCoveringMap f) : Injective f := by
  intro a b hab
  let γ : Path a b := PathConnectedSpace.somePath a b
  let p : Path (f a) (f a) := (γ.map hf.continuous).cast rfl hab
  let u : CoverFiber f (f a) := ⟨a,rfl⟩
  let L : CoverPathLift f p a := ⟨b,γ,fun _ => rfl⟩
  have hh : p.Homotopic (Path.refl (f a)) :=
    SimplyConnectedSpace.paths_homotopic p _
  have ht := coveringTransportHomotopic hf hh u
  have h₀ := coveringTransportFromLift hf p u L
  have h₁ : (coveringTransport hf p u).val=a := by
    rw [ht,coveringTransportRefl]
  exact h₁.symm.trans h₀

/-- No-return for the compact actual local-homeomorphic endpoint map. -/
theorem compactLocalHomeomorphSimplyConnectedInjective [CompactSpace E]
    [T2Space E] [T2Space X] [PathConnectedSpace E] [SimplyConnectedSpace X]
    (hf : IsLocalHomeomorph f) : Injective f :=
  coveringSimplyConnectedInjective (compactLocalHomeomorphCovering hf)

/-- Specialization to the exact coordinate round sphere occurring in
the Randers proof. The only global source hypotheses are its actual
compact, Hausdorff and path-connected topology. -/
theorem sphereCompactLocalHomeomorphNoReturn {n : ℕ} (hn : 2≤n)
    [CompactSpace E] [T2Space E] [PathConnectedSpace E]
    (f : E → RoundSphereType n) (hf : IsLocalHomeomorph f) :
    Injective f := by
  letI := sphereCoordinateSimplyConnected n hn
  exact compactLocalHomeomorphSimplyConnectedInjective hf

end NoReturn
end
end HomogeneousRanders
