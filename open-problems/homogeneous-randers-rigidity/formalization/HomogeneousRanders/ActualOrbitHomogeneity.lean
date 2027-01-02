import HomogeneousRanders.ActualOrbitForwardDistance

/-! The transitive centralizer yields transitive distance-isometries
on the genuine finite quotient; no action on a formal label set is
substituted for the topological quotient. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Topology
variable {E : Type*} [TopologicalSpace E] [T2Space E] [CompactSpace E]
  [SimplyConnectedSpace E]

theorem actualCentralizingConjugation (Γ : ActualHomeomorphGroup E)
    (U : E ≃ₜ E) (h : ∀ g∈Γ.carrier,∀ x,U (g x)=g (U x)) :
    ∀ g : E ≃ₜ E,g∈Γ.carrier ↔ (U.symm.trans g).trans U∈Γ.carrier := by
  -- Retain the original section instances in the exported declaration.
  have _ctx : T2Space E ∧ CompactSpace E ∧ SimplyConnectedSpace E := ⟨inferInstance,inferInstance,inferInstance⟩
  intro g
  constructor
  · intro hg
    have he : (U.symm.trans g).trans U=g := by
      ext x
      change U (g (U.symm x))=g x
      rw [h g hg,U.apply_symm_apply]
    rwa [he]
  · intro hg
    let k := (U.symm.trans g).trans U
    have hk : ∀ x,U (k x)=k (U x) := h k hg
    have he : k=g := by
      ext x
      have hh := hk x
      change U (U (g (U.symm x)))=U (g (U.symm (U x))) at hh
      rw [U.symm_apply_apply] at hh
      exact U.injective hh
    exact he ▸ hg

theorem actualCentralizingDeckConjugates
    (Γ : ActualHomeomorphGroup E) (hfin : Γ.carrier.Finite)
    (hfree : ∀ g∈Γ.carrier,g≠Homeomorph.refl E → ∀ x,g x≠x)
    (a : E) (U : E ≃ₜ E) (h : ∀ g∈Γ.carrier,∀ x,U (g x)=g (U x)) :
    ActualDeckConjugating (actualOrbitProjection Γ) (actualOrbitProjection Γ) U := by
  constructor
  · intro D x
    have hD := actualFiniteOrbitAllDeck Γ hfin hfree a D
    rw [h D.val hD,D.property]
  · intro D x
    have hD := actualFiniteOrbitAllDeck Γ hfin hfree a D
    have he : U.symm (D.val x)=D.val (U.symm x) := by
      apply U.injective
      rw [U.apply_symm_apply,h D.val hD,U.apply_symm_apply]
    rw [he,D.property]

def actualOrbitCentralizerDescends (Γ : ActualHomeomorphGroup E)
    (hfin : Γ.carrier.Finite)
    (hfree : ∀ g∈Γ.carrier,g≠Homeomorph.refl E → ∀ x,g x≠x)
    (hE : ActualLocalPathBasis E) (a : E) (U : E ≃ₜ E)
    (h : ∀ g∈Γ.carrier,∀ x,U (g x)=g (U x)) :
    ActualOrbitQuotient Γ ≃ₜ ActualOrbitQuotient Γ := by
  letI := actualFiniteOrbitQuotientT2 Γ hfin
  let hp := actualFiniteOrbitCovering Γ hfin hfree
  exact actualNormalizerDescends hp hp
    (actualOrbitProjectionSurjective Γ) (actualOrbitProjectionSurjective Γ)
    (actualOrbitProjectionOpen Γ) (actualOrbitProjectionOpen Γ) hE hE U
    (actualCentralizingDeckConjugates Γ hfin hfree a U h)

theorem actualOrbitCentralizerDescendsOver (Γ : ActualHomeomorphGroup E)
    (hfin : Γ.carrier.Finite)
    (hfree : ∀ g∈Γ.carrier,g≠Homeomorph.refl E → ∀ x,g x≠x)
    (hE : ActualLocalPathBasis E) (a : E) (U : E ≃ₜ E)
    (h : ∀ g∈Γ.carrier,∀ x,U (g x)=g (U x)) (x : E) :
    actualOrbitCentralizerDescends Γ hfin hfree hE a U h (actualOrbitProjection Γ x)=
      actualOrbitProjection Γ (U x) :=
  actualNormalizerDescendsOver (actualFiniteOrbitCovering Γ hfin hfree) (actualFiniteOrbitCovering Γ hfin hfree)
    (actualOrbitProjectionSurjective Γ) (actualOrbitProjectionSurjective Γ)
    (actualOrbitProjectionOpen Γ) (actualOrbitProjectionOpen Γ) hE hE U
    (actualCentralizingDeckConjugates Γ hfin hfree a U h) x

theorem actualOrbitHomogeneousFromCentralizer
    (Γ : ActualHomeomorphGroup E) (hfin : Γ.carrier.Finite)
    (hfree : ∀ g∈Γ.carrier,g≠Homeomorph.refl E → ∀ x,g x≠x)
    (hE : ActualLocalPathBasis E)
    (d : E → E → ℝ) (hd : ActualActionDistanceIsometric Γ d)
    (htrans : ∀ x y,∃ U : E ≃ₜ E,
      U x=y ∧ (∀ a b,d (U a) (U b)=d a b) ∧
        ∀ g∈Γ.carrier,∀ z,U (g z)=g (U z)) :
    ∀ q r : ActualOrbitQuotient Γ,∃ V : ActualOrbitQuotient Γ ≃ₜ ActualOrbitQuotient Γ,
      V q=r ∧ ∀ s t,actualQuotientForwardDistance Γ d (V s) (V t)=
        actualQuotientForwardDistance Γ d s t := by
  intro q r
  obtain ⟨x,rfl⟩ := actualOrbitProjectionSurjective Γ q
  obtain ⟨y,rfl⟩ := actualOrbitProjectionSurjective Γ r
  obtain ⟨U,hxy,hU,hc⟩ := htrans x y
  let V := actualOrbitCentralizerDescends Γ hfin hfree hE x U hc
  have hV := actualOrbitCentralizerDescendsOver Γ hfin hfree hE x U hc
  refine ⟨V,by rw [hV,hxy],?_⟩
  exact actualQuotientConjugationDistance Γ Γ d d hd hd U V hU
    (actualCentralizingConjugation Γ U hc) hV

end
end HomogeneousRanders
