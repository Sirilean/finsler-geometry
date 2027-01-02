import HomogeneousRanders.AbstractConstantFlagUniversalSphere
import HomogeneousRanders.ActualFiniteFreeQuotient

/-! A genuine simply connected spherical covering of an arbitrary
Hausdorff target has a finite free deck group. The base is
homeomorphic to the actual orbit quotient of that deck action;
there is no independent quotient-orbit premise. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Topology
variable {n : ℕ} {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

theorem abstractLocalPathBasisTransfer
    (e : RoundSphereType n ≃ₜ E) : ActualLocalPathBasis E := by
  intro U hU y hy
  obtain ⟨W,hWo,hyW,hWU,hpath⟩ :=
    actualSphereLocalPathBasis n (e ⁻¹' U) (hU.preimage e.continuous) (e.symm y)
      (by simpa using hy)
  let V := e '' W
  refine ⟨V,e.isOpenMap W hWo,⟨e.symm y,hyW,e.apply_symm_apply y⟩,?_,?_⟩
  · rintro z ⟨u,hu,rfl⟩
    exact hWU hu
  · rintro z ⟨u,hu,rfl⟩
    obtain ⟨p,hp⟩ := hpath u hu
    let q := (p.map e.continuous).cast (e.apply_symm_apply y).symm rfl
    exact ⟨q,fun t=>hp t⟩

def abstractDeckAction (p : E→X) : ActualHomeomorphGroup E where
  carrier := {D | ∀ x,p (D x)=p x}
  identity := fun _=>rfl
  inverse := fun D hD x=>by
    have h := hD (D.symm x)
    simpa using h.symm
  product := fun g hg h hh x=>(hh (g x)).trans (hg x)

theorem abstractCompactCoverDeckFinite [CompactSpace E] [T2Space X]
    [PathConnectedSpace E] {p : E→X} (hp : IsCoveringMap p) (a : E) :
    (abstractDeckAction p).carrier.Finite := by
  have hc : IsCompact (p ⁻¹' ({p a}:Set X)) :=
    (isClosed_singleton.preimage hp.continuous).isCompact
  letI : CompactSpace (CoverFiber p (p a)) := isCompact_iff_compactSpace.mp hc
  letI : DiscreteTopology (CoverFiber p (p a)) := (hp (p a)).1
  letI : Finite (CoverFiber p (p a)) := finite_of_compact_of_discrete
  let f : ActualDeck p→CoverFiber p (p a) := fun D=>⟨D.val a,mem_singleton_iff.mpr (D.property a)⟩
  letI : Finite (ActualDeck p) := Finite.of_injective f (fun D T h=>
    actualDeckEvaluationInjective hp a (congrArg Subtype.val h))
  letI : Finite (abstractDeckAction p).carrier := inferInstanceAs (Finite (ActualDeck p))
  exact Set.toFinite _

theorem abstractCoverDeckFree [PathConnectedSpace E]
    {p : E→X} (hp : IsCoveringMap p) :
    ∀ g∈(abstractDeckAction p).carrier,g≠Homeomorph.refl E→∀ x,g x≠x := by
  intro g hg hne x hx
  let D : ActualDeck p := ⟨g,hg⟩
  have he := actualDeckActsFreely hp D x hx
  exact hne (congrArg Subtype.val he)

theorem abstractCoverDeckFiber [SimplyConnectedSpace E]
    {p : E→X} (hp : IsCoveringMap p) (hE : ActualLocalPathBasis E) (a b : E) :
    p a=p b ↔ ∃ g∈(abstractDeckAction p).carrier,g a=b := by
  constructor
  · intro h
    obtain ⟨D,hD,_⟩ := actualDeckFiberTransitive hp hE a b h.symm
    exact ⟨D.val,D.property,hD⟩
  · rintro ⟨g,hg,rfl⟩
    exact (hg a).symm

def abstractDeckOrbitToBase (p : E→X) : ActualOrbitQuotient (abstractDeckAction p)→X :=
  Quotient.lift p (fun a b h=>by
    obtain ⟨g,hg,rfl⟩ := h
    exact (hg a).symm)

noncomputable def abstractCoverDeckOrbitHomeomorph [CompactSpace E] [T2Space X]
    [SimplyConnectedSpace E] {p : E→X} (hp : IsCoveringMap p)
    (hps : Surjective p) (hE : ActualLocalPathBasis E) :
    ActualOrbitQuotient (abstractDeckAction p) ≃ₜ X := by
  let f := abstractDeckOrbitToBase p
  have hc : Continuous f := hp.continuous.quotient_lift _
  have hb : Bijective f := by
    constructor
    · intro a b hab
      obtain ⟨u,rfl⟩ := Quotient.exists_rep a
      obtain ⟨v,rfl⟩ := Quotient.exists_rep b
      change p u=p v at hab
      exact Quotient.sound ((abstractCoverDeckFiber hp hE u v).mp hab)
    · intro x
      obtain ⟨u,hu⟩ := hps x
      exact ⟨Quotient.mk _ u,hu⟩
  exact (Equiv.ofBijective f hb).toHomeomorphOfContinuousClosed hc hc.isClosedMap

/-- The actual covering upstairs is compact once the geometric
constant-flag exponential establishes the sphere homeomorphism.
This gives a finite free deck group and identifies its base with
the genuine orbit quotient. -/
theorem abstractConstantFlagCoverDeckQuotient [SimplyConnectedSpace E] [T2Space E] [T2Space X]
    (hn : 2≤n) (G H : CollapseGauge n)
    (P : AbstractConstantFlagExponentialGeometry (X:=E) G H)
    {p : E→X} (hp : IsCoveringMap p) (hs : Surjective p) :
    Nonempty (RoundSphereType n ≃ₜ E) ∧
    (abstractDeckAction p).carrier.Finite ∧
    (∀ g∈(abstractDeckAction p).carrier,g≠Homeomorph.refl E→∀ x,g x≠x) ∧
    Nonempty (ActualOrbitQuotient (abstractDeckAction p) ≃ₜ X) := by
  obtain ⟨e⟩ := abstractConstantFlagUniversalSphere hn G H P
  letI := actualCoordinateSphereCompactSpace n
  letI : CompactSpace E := isCompact_univ_iff.mp (by simpa [Set.image_univ,e.surjective.range_eq] using (isCompact_univ.image e.continuous))
  let a := e (collapsedNorthPole n)
  exact ⟨⟨e⟩,abstractCompactCoverDeckFinite hp a,abstractCoverDeckFree hp,
    ⟨abstractCoverDeckOrbitHomeomorph hp hs (abstractLocalPathBasisTransfer e)⟩⟩

end
end HomogeneousRanders
