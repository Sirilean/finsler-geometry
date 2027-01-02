import HomogeneousRanders.AbstractActualUniversalSphere
import HomogeneousRanders.AbstractUniversalSphereDeckQuotient

/-! The actual universal-cover sphere theorem supplies the
finite free deck quotient of the original homogeneous metric.
No separate spherical-cover premise or stipulated exponential
geometry remains. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Topology
universe u v w
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  {E : Type w} [TopologicalSpace E] [T2Space E] [SimplyConnectedSpace E]

theorem abstractActualHomogeneousConstantFlagFiniteDeckQuotient
    (p : E→M) (hp : IsCoveringMap p) (hs : Surjective p)
    (hn : 2≤n) (hH : AbstractAtlasHomogeneous A) (hK : AbstractAtlasConstantFlag A 1)
    (x₀ : M) (e₀ : E) :
    Nonempty (RoundSphereType n ≃ₜ E) ∧
    (abstractDeckAction p).carrier.Finite ∧
    (∀ g∈(abstractDeckAction p).carrier,g≠Homeomorph.refl E→∀ x,g x≠x) ∧
    Nonempty (ActualOrbitQuotient (abstractDeckAction p) ≃ₜ M) := by
  obtain ⟨e⟩ := abstractActualHomogeneousConstantFlagUniversalSphere A p hp hn hH hK x₀ e₀
  letI := actualCoordinateSphereCompactSpace n
  letI : CompactSpace E := ⟨by rw [←Set.range_eq_univ.mpr e.surjective]; exact isCompact_range e.continuous⟩
  exact ⟨⟨e⟩,abstractCompactCoverDeckFinite hp e₀,abstractCoverDeckFree hp,
    ⟨abstractCoverDeckOrbitHomeomorph hp hs (abstractLocalPathBasisTransfer e)⟩⟩

end
end HomogeneousRanders
