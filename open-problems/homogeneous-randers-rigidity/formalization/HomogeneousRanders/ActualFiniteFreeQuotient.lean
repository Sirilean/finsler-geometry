import HomogeneousRanders.ActualCoverNormalizer
import HomogeneousRanders.ActualExpLiftCovering

/-! Genuine topological orbit quotient of a finite free action.
The acting transformations are homeomorphisms, not an abstract
group declared to be the deck group in advance. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Topology

variable {E : Type*} [TopologicalSpace E]

structure ActualHomeomorphGroup (E : Type*) [TopologicalSpace E] where
  carrier : Set (E ≃ₜ E)
  identity : Homeomorph.refl E∈carrier
  inverse : ∀ g∈carrier,g.symm∈carrier
  product : ∀ g∈carrier,∀ h∈carrier,g.trans h∈carrier

def actualOrbitSetoid (Γ : ActualHomeomorphGroup E) : Setoid E where
  r x y := ∃ g∈Γ.carrier,g x=y
  iseqv :=
    ⟨fun x => ⟨Homeomorph.refl E,Γ.identity,rfl⟩,
     fun ⟨g,hg,hxy⟩ => ⟨g.symm,Γ.inverse g hg,by rw [←hxy,g.symm_apply_apply]⟩,
     fun ⟨g,hg,hxy⟩ ⟨h,hh,hyz⟩ =>
       ⟨g.trans h,Γ.product g hg h hh,by change h (g _) = _;rw [hxy,hyz]⟩⟩

abbrev ActualOrbitQuotient (Γ : ActualHomeomorphGroup E) :=
  Quotient (actualOrbitSetoid Γ)

def actualOrbitProjection (Γ : ActualHomeomorphGroup E) : E → ActualOrbitQuotient Γ :=
  Quotient.mk _

theorem actualOrbitProjectionSurjective (Γ : ActualHomeomorphGroup E) :
    Surjective (actualOrbitProjection Γ) := fun y => Quotient.exists_rep y

theorem actualOrbitProjectionContinuous (Γ : ActualHomeomorphGroup E) :
    Continuous (actualOrbitProjection Γ) := continuous_quotient_mk'

theorem actualOrbitProjectionFiber (Γ : ActualHomeomorphGroup E) (x y : E) :
    actualOrbitProjection Γ x=actualOrbitProjection Γ y ↔
      ∃ g∈Γ.carrier,g x=y :=
  ⟨Quotient.exact,fun h => Quotient.sound (s := actualOrbitSetoid Γ) h⟩

theorem actualOrbitSaturation (Γ : ActualHomeomorphGroup E) (U : Set E) :
    actualOrbitProjection Γ ⁻¹' (actualOrbitProjection Γ '' U) =
      ⋃ g : Γ.carrier,g.val '' U := by
  ext y
  constructor
  · rintro ⟨x,hx,hxy⟩
    obtain ⟨g,hg,h⟩ := (actualOrbitProjectionFiber Γ x y).mp hxy
    exact mem_iUnion.mpr ⟨⟨g,hg⟩,x,hx,h⟩
  · intro hy
    obtain ⟨g,x,hx,hxy⟩ := mem_iUnion.mp hy
    exact ⟨x,hx,(actualOrbitProjectionFiber Γ x y).mpr ⟨g.val,g.property,hxy⟩⟩

theorem actualOrbitProjectionOpen (Γ : ActualHomeomorphGroup E) :
    IsOpenMap (actualOrbitProjection Γ) := by
  intro U hU
  change IsOpen (actualOrbitProjection Γ ⁻¹' (actualOrbitProjection Γ '' U))
  rw [actualOrbitSaturation]
  exact isOpen_iUnion (fun g => g.val.isOpenMap _ hU)

/-- Hausdorff separation at the finite orbit points provides an
    actual common neighbourhood disjoint from all nonidentity translates. -/
theorem actualFiniteFreeOrbitNeighbourhood [T2Space E]
    (Γ : ActualHomeomorphGroup E) (hfin : Γ.carrier.Finite)
    (hfree : ∀ g∈Γ.carrier,g≠Homeomorph.refl E → ∀ x,g x≠x)
    (x : E) : ∃ U : Set E, IsOpen U ∧ x∈U ∧
        ∀ g∈Γ.carrier,g≠Homeomorph.refl E → Disjoint U (g '' U) := by
  classical
  letI : Finite Γ.carrier := hfin.to_subtype
  have hs : ∀ g : Γ.carrier, ∃ U : Set E, IsOpen U ∧ x∈U ∧
      (g.val≠Homeomorph.refl E → Disjoint U (g.val '' U)) := by
    intro g
    by_cases he : g.val=Homeomorph.refl E
    · exact ⟨univ,isOpen_univ,mem_univ _,fun hn => (hn he).elim⟩
    · obtain ⟨V,W,hVo,hWo,hxV,hgxW,hVW⟩ := t2_separation (hfree g.val g.property he x).symm
      refine ⟨V ∩ g.val ⁻¹' W,hVo.inter (hWo.preimage g.val.continuous),
        ⟨hxV,hgxW⟩,fun _ => ?_⟩
      apply hVW.mono inter_subset_left
      rintro _ ⟨y,hy,rfl⟩
      exact hy.2
  choose U hU using hs
  let V := ⋂ g,U g
  refine ⟨V,isOpen_iInter_of_finite (fun g => (hU g).1),
    mem_iInter.mpr (fun g => (hU g).2.1),?_⟩
  intro g hg hne
  let i : Γ.carrier := ⟨g,hg⟩
  have hsub : V⊆U i := iInter_subset U i
  exact ((hU i).2.2 hne).mono hsub (Set.image_mono hsub)

theorem actualFiniteFreeOrbitLocalHomeomorph [T2Space E]
    (Γ : ActualHomeomorphGroup E) (hfin : Γ.carrier.Finite)
    (hfree : ∀ g∈Γ.carrier,g≠Homeomorph.refl E → ∀ x,g x≠x) :
    IsLocalHomeomorph (actualOrbitProjection Γ) := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  obtain ⟨U,hU,hx,hdisj⟩ := actualFiniteFreeOrbitNeighbourhood Γ hfin hfree x
  refine ⟨U,hU.mem_nhds hx,?_⟩
  apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
  refine ⟨(actualOrbitProjectionContinuous Γ).comp continuous_subtype_val,?_,?_⟩
  · intro a b hab
    obtain ⟨g,hg,he⟩ := (actualOrbitProjectionFiber Γ a.val b.val).mp hab
    by_cases h : g=Homeomorph.refl E
    · subst g
      exact Subtype.ext he
    · exact (Set.disjoint_left.mp (hdisj g hg h) b.property ⟨a.val,a.property,he⟩).elim
  · intro V hV
    have hVo : IsOpen ((Subtype.val : U→E) '' V) :=
      hU.isOpenMap_subtype_val _ hV
    change IsOpen ((actualOrbitProjection Γ ∘ (Subtype.val : U→E)) '' V)
    simpa only [Set.image_image,Function.comp_def] using actualOrbitProjectionOpen Γ _ hVo

end
end HomogeneousRanders
