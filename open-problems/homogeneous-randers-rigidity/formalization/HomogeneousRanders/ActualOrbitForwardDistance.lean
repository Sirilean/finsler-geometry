import HomogeneousRanders.ActualFiniteOrbitCovering
import HomogeneousRanders.ActualSphereDistanceTransport

/-! Forward displacements on the finite orbit quotient. The finite
orbit distance is written on the actual quotient type and all changes
of representatives are proved. An identification with the length
distance of a smooth manifold quotient requires the separate local
isometric chart/path-lift argument. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function
variable {E : Type*} [TopologicalSpace E]

def ActualActionDistanceIsometric (Γ : ActualHomeomorphGroup E)
    (d : E → E → ℝ) : Prop :=
  ∀ g∈Γ.carrier,∀ x y,d (g x) (g y)=d x y

def actualOrbitDistanceValues (Γ : ActualHomeomorphGroup E)
    (d : E → E → ℝ) (x y : E) : Set ℝ :=
  {r | ∃ g∈Γ.carrier,d x (g y)=r}

theorem actualOrbitDistanceValuesRepresentative (Γ : ActualHomeomorphGroup E)
    (d : E → E → ℝ) (hd : ActualActionDistanceIsometric Γ d)
    (a b : E ≃ₜ E) (ha : a∈Γ.carrier) (hb : b∈Γ.carrier) (x y : E) :
    actualOrbitDistanceValues Γ d (a x) (b y)=actualOrbitDistanceValues Γ d x y := by
  ext r
  constructor
  · rintro ⟨g,hg,hr⟩
    let h := (b.trans g).trans a.symm
    refine ⟨h,Γ.product _ (Γ.product b hb g hg) _ (Γ.inverse a ha),?_⟩
    have he := hd a ha x (h y)
    change d (a x) (a (a.symm (g (b y))))=d x (h y) at he
    rw [a.apply_symm_apply] at he
    exact he.symm.trans hr
  · rintro ⟨g,hg,hr⟩
    let h := (b.symm.trans g).trans a
    refine ⟨h,Γ.product _ (Γ.product _ (Γ.inverse b hb) g hg) a ha,?_⟩
    change d (a x) (a (g (b.symm (b y))))=r
    rw [b.symm_apply_apply,hd a ha,hr]

def actualOrbitRepresentative (Γ : ActualHomeomorphGroup E) (q : ActualOrbitQuotient Γ) : E :=
  Classical.choose (actualOrbitProjectionSurjective Γ q)

theorem actualOrbitRepresentativeOver (Γ : ActualHomeomorphGroup E) (q : ActualOrbitQuotient Γ) :
    actualOrbitProjection Γ (actualOrbitRepresentative Γ q)=q :=
  Classical.choose_spec (actualOrbitProjectionSurjective Γ q)

def actualQuotientForwardDistance (Γ : ActualHomeomorphGroup E)
    (d : E → E → ℝ) (q r : ActualOrbitQuotient Γ) : ℝ :=
  sInf (actualOrbitDistanceValues Γ d (actualOrbitRepresentative Γ q)
    (actualOrbitRepresentative Γ r))

theorem actualQuotientForwardDistanceMk (Γ : ActualHomeomorphGroup E)
    (d : E → E → ℝ) (hd : ActualActionDistanceIsometric Γ d) (x y : E) :
    actualQuotientForwardDistance Γ d (actualOrbitProjection Γ x)
      (actualOrbitProjection Γ y)=sInf (actualOrbitDistanceValues Γ d x y) := by
  obtain ⟨a,ha,hax⟩ := (actualOrbitProjectionFiber Γ x _).mp
    (actualOrbitRepresentativeOver Γ (actualOrbitProjection Γ x)).symm
  obtain ⟨b,hb,hby⟩ := (actualOrbitProjectionFiber Γ y _).mp
    (actualOrbitRepresentativeOver Γ (actualOrbitProjection Γ y)).symm
  unfold actualQuotientForwardDistance
  rw [←hax,←hby,actualOrbitDistanceValuesRepresentative Γ d hd a b ha hb]

theorem actualOrbitDistanceValuesFinite (Γ : ActualHomeomorphGroup E)
    (hfin : Γ.carrier.Finite) (d : E → E → ℝ) (x y : E) :
    (actualOrbitDistanceValues Γ d x y).Finite := by
  have he : actualOrbitDistanceValues Γ d x y=(fun g : E ≃ₜ E => d x (g y)) '' Γ.carrier := by
    ext r; rfl
  rw [he]
  exact hfin.image _

theorem actualOrbitDistanceValuesNonempty (Γ : ActualHomeomorphGroup E)
    (d : E → E → ℝ) (x y : E) :
    (actualOrbitDistanceValues Γ d x y).Nonempty :=
  ⟨d x y,Homeomorph.refl E,Γ.identity,rfl⟩

/-- Exact preservation of the entire finite list of forward
displacements under any conjugating sphere isometry. -/
theorem actualOrbitDistanceValuesConjugation
    {E' : Type*} [TopologicalSpace E']
    (Γ : ActualHomeomorphGroup E) (Λ : ActualHomeomorphGroup E')
    (d : E → E → ℝ) (d' : E' → E' → ℝ)
    (U : E ≃ₜ E') (hU : ∀ x y,d' (U x) (U y)=d x y)
    (h : ∀ g : E ≃ₜ E, g∈Γ.carrier ↔ (U.symm.trans g).trans U∈Λ.carrier)
    (x y : E) :
    actualOrbitDistanceValues Λ d' (U x) (U y)=actualOrbitDistanceValues Γ d x y := by
  ext r
  constructor
  · rintro ⟨g,hg,hr⟩
    let k := (U.trans g).trans U.symm
    have hk : k∈Γ.carrier := (h k).mpr (by
      have he : (U.symm.trans k).trans U=g := by
        ext z
        change U (U.symm (g (U (U.symm z))))=g z
        simp
      rwa [he])
    refine ⟨k,hk,?_⟩
    have he := hU x (k y)
    change d' (U x) (U (U.symm (g (U y))))=d x (k y) at he
    rw [U.apply_symm_apply] at he
    exact he.symm.trans hr
  · rintro ⟨g,hg,hr⟩
    refine ⟨(U.symm.trans g).trans U,(h g).mp hg,?_⟩
    change d' (U x) (U (g (U.symm (U y))))=r
    rw [U.symm_apply_apply,hU,hr]

/-- Induced map on the genuine orbit quotient preserves the forward
distance defined from the finite displacement list. -/
theorem actualQuotientConjugationDistance
    {E' : Type*} [TopologicalSpace E']
    (Γ : ActualHomeomorphGroup E) (Λ : ActualHomeomorphGroup E')
    (d : E → E → ℝ) (d' : E' → E' → ℝ)
    (hd : ActualActionDistanceIsometric Γ d) (hd' : ActualActionDistanceIsometric Λ d')
    (U : E ≃ₜ E') (V : ActualOrbitQuotient Γ → ActualOrbitQuotient Λ)
    (hU : ∀ x y,d' (U x) (U y)=d x y)
    (h : ∀ g : E ≃ₜ E, g∈Γ.carrier ↔ (U.symm.trans g).trans U∈Λ.carrier)
    (hV : ∀ x,V (actualOrbitProjection Γ x)=actualOrbitProjection Λ (U x))
    (q r : ActualOrbitQuotient Γ) :
    actualQuotientForwardDistance Λ d' (V q) (V r)=
      actualQuotientForwardDistance Γ d q r := by
  obtain ⟨x,rfl⟩ := actualOrbitProjectionSurjective Γ q
  obtain ⟨y,rfl⟩ := actualOrbitProjectionSurjective Γ r
  rw [hV,hV,actualQuotientForwardDistanceMk Λ d' hd',
    actualQuotientForwardDistanceMk Γ d hd,
    actualOrbitDistanceValuesConjugation Γ Λ d d' U hU h]

end
end HomogeneousRanders
