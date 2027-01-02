import HomogeneousRanders.ActualFiniteFreeQuotient
import HomogeneousRanders.ActualExpLiftCovering
import HomogeneousRanders.ActualSmoothCompactExtension

/-! Local smooth charts of the genuine sphere quotient. The charts
are actual open sheets of its proven local homeomorphism. Changes
of sheets are locally one actual element of the smooth isometric
finite action; no new quotient differentiable structure is assumed. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
variable {n : ℕ}

abbrev ActualSphereQuotient (Γ : ActualHomeomorphGroup (RoundSphereType n)) :=
  ActualOrbitQuotient Γ

def ActualSmoothSphereAction (F : SphereMetric (Fin (n+1)))
    (Γ : ActualHomeomorphGroup (RoundSphereType n)) : Prop :=
  ∀ g∈Γ.carrier,∃ D : SphereDiffeomorphism (Fin (n+1)),
    MetricIsometry F D ∧ ∀ x : RoundSphereType n,(g x).val=D.f x.val

variable (Γ : ActualHomeomorphGroup (RoundSphereType n))

structure ActualOrbitSheet where
  W : Set (ActualSphereQuotient Γ)
  openW : IsOpen W
  sectionMap : W → RoundSphereType n
  continuousSection : Continuous sectionMap
  over : ∀ q,actualOrbitProjection Γ (sectionMap q)=q.val

theorem actualOrbitSheetAt
    (hfin : Γ.carrier.Finite)
    (hfree : ∀ g∈Γ.carrier,g≠Homeomorph.refl (RoundSphereType n) → ∀ x,g x≠x)
    (q : ActualSphereQuotient Γ) :
    ∃ S : ActualOrbitSheet Γ,q∈S.W := by
  obtain ⟨x,hx⟩ := actualOrbitProjectionSurjective Γ q
  obtain ⟨e,he,heq⟩ := actualFiniteFreeOrbitLocalHomeomorph Γ hfin hfree x
  have hq : q∈e.target := by
    rw [←hx,heq]
    exact e.map_source he
  let S : ActualOrbitSheet Γ :=
    ⟨e.target,e.open_target,fun w=>e.symm w.val,
     e.continuousOn_invFun.comp_continuous continuous_subtype_val (fun w=>w.property),
     fun w=>by rw [heq]; exact e.right_inv w.property⟩
  exact ⟨S,hq⟩

theorem actualOrbitSheetOpenEmbedding
    (hfin : Γ.carrier.Finite)
    (hfree : ∀ g∈Γ.carrier,g≠Homeomorph.refl (RoundSphereType n) → ∀ x,g x≠x)
    (S : ActualOrbitSheet Γ) : IsOpenEmbedding S.sectionMap := by
  have hf := actualFiniteFreeOrbitLocalHomeomorph Γ hfin hfree
  apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
  refine ⟨S.continuousSection,?_,?_⟩
  · intro a b he
    apply Subtype.ext
    rw [←S.over a,←S.over b,he]
  · intro V hV
    let W := (Subtype.val : S.W→ActualSphereQuotient Γ) '' V
    have hWo : IsOpen W := S.openW.isOpenMap_subtype_val _ hV
    let s : W → RoundSphereType n := fun w=>S.sectionMap
      ⟨w.val,by obtain ⟨v,hv,hvw⟩:=w.property;exact hvw ▸ v.property⟩
    have hs : Continuous s :=
      S.continuousSection.comp (continuous_subtype_val.subtype_mk _)
    have he : range s=S.sectionMap '' V := by
      ext z
      constructor
      · rintro ⟨w,rfl⟩
        obtain ⟨v,hv,hvw⟩ := w.property
        exact ⟨v,hv,congrArg S.sectionMap (Subtype.ext hvw)⟩
      · rintro ⟨v,hv,rfl⟩
        exact ⟨⟨v.val,v,hv,rfl⟩,rfl⟩
    rw [←he]
    exact actualLiftSectionOpen hf W hWo s hs (fun w=>S.over _)

/-- Two genuine local inverse sheets coincide up to one fixed deck
element near every point of overlap. The equality follows from
local injectivity at the common translated point. -/
theorem actualOrbitSheetTransition
    (hfin : Γ.carrier.Finite)
    (hfree : ∀ g∈Γ.carrier,g≠Homeomorph.refl (RoundSphereType n) → ∀ x,g x≠x)
    (S T : ActualOrbitSheet Γ) (q : ↥(S.W ∩ T.W : Set (ActualSphereQuotient Γ))) :
    ∃ g∈Γ.carrier, ∃ V : Set ↥(S.W ∩ T.W : Set (ActualSphereQuotient Γ)), IsOpen V ∧ q∈V ∧
      ∀ r∈V,T.sectionMap ⟨r.val,r.property.2⟩=
        g (S.sectionMap ⟨r.val,r.property.1⟩) := by
  let s : ↥(S.W ∩ T.W : Set (ActualSphereQuotient Γ))→RoundSphereType n := fun r=>S.sectionMap ⟨r.val,r.property.1⟩
  let t : ↥(S.W ∩ T.W : Set (ActualSphereQuotient Γ))→RoundSphereType n := fun r=>T.sectionMap ⟨r.val,r.property.2⟩
  have hs : Continuous s := S.continuousSection.comp (continuous_subtype_val.subtype_mk _)
  have ht : Continuous t := T.continuousSection.comp (continuous_subtype_val.subtype_mk _)
  have he : actualOrbitProjection Γ (s q)=actualOrbitProjection Γ (t q) :=
    (S.over _).trans (T.over ⟨q.val,q.property.2⟩).symm
  obtain ⟨g,hg,hEq⟩ := (actualOrbitProjectionFiber Γ _ _).mp he
  obtain ⟨U,hU,hqU,hinj⟩ :=
    (actualFiniteFreeOrbitLocalHomeomorph Γ hfin hfree).isLocallyInjective (t q)
  let V := t ⁻¹' U ∩ (g ∘ s) ⁻¹' U
  refine ⟨g,hg,V,(hU.preimage ht).inter (hU.preimage (g.continuous.comp hs)),
    ⟨hqU,by change g (s q)∈U;rw [hEq];exact hqU⟩,?_⟩
  intro r hr
  apply hinj hr.1 hr.2
  have hG := (actualOrbitProjectionFiber Γ (s r) (g (s r))).mpr ⟨g,hg,rfl⟩
  exact (T.over _).trans ((S.over ⟨r.val,r.property.1⟩).symm.trans hG)

theorem actualOrbitSheetSmoothIsometricTransition
    (hfin : Γ.carrier.Finite)
    (hfree : ∀ g∈Γ.carrier,g≠Homeomorph.refl (RoundSphereType n) → ∀ x,g x≠x)
    (F : SphereMetric (Fin (n+1))) (hsmooth : ActualSmoothSphereAction F Γ)
    (S T : ActualOrbitSheet Γ) (q : ↥(S.W ∩ T.W : Set (ActualSphereQuotient Γ))) :
    ∃ D : SphereDiffeomorphism (Fin (n+1)),MetricIsometry F D ∧
      ∃ V : Set ↥(S.W ∩ T.W : Set (ActualSphereQuotient Γ)),IsOpen V ∧ q∈V ∧
      ∀ r∈V,(T.sectionMap ⟨r.val,r.property.2⟩).val =
        D.f (S.sectionMap ⟨r.val,r.property.1⟩).val := by
  obtain ⟨g,hg,V,hV,hq,hEq⟩ := actualOrbitSheetTransition Γ hfin hfree S T q
  obtain ⟨D,hD,hRep⟩ := hsmooth g hg
  exact ⟨D,hD,V,hV,hq,fun r hr=>by rw [hEq r hr,hRep]⟩

end
end HomogeneousRanders
