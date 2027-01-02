import HomogeneousRanders.ActualSphereActionRelativeLogDirections

/-! The direction space of an actual closed subgroup in a
compact group's matrix representation is a genuine subspace
of the ambient Lie directions. Its exponential lies in the
subgroup globally, and near zero this membership criterion is
an equivalence. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology

section
variable {G:Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

def actualMatrixRestrictedDirections (D:ActualFiniteMatrixEmbedding G)
    (H:Subgroup G) [CompactSpace H]:Submodule ℝ (actualMatrixGroupDirections D):=
  (actualMatrixGroupDirections (actualFiniteMatrixEmbedding_restrict D H)).comap
    (actualMatrixGroupDirections D).subtype

end

theorem actualMatrixRestrictedDirections_exp_mem {G:Type*} [Group G] [TopologicalSpace G] [CompactSpace G] (D:ActualFiniteMatrixEmbedding G)
    (H:Subgroup G) [CompactSpace H] {x:actualMatrixGroupDirections D}
    (hx:x∈actualMatrixRestrictedDirections D H):actualMatrixGroupExp D x∈H:=by
  let E:=actualFiniteMatrixEmbedding_restrict D H
  let y:actualMatrixGroupDirections E:=⟨x.val,hx⟩
  let h:=actualMatrixGroupExp E y
  have he:actualMatrixGroupExp D x=h.val:=by
    apply D.injectiveφ
    apply Units.ext
    rw [actualMatrixGroupExp_value]
    exact (actualMatrixGroupExp_value E y).symm
  exact he.symm ▸ h.property

theorem actualMatrixRestrictedDirections_nearExp_iff {G:Type*} [Group G] [TopologicalSpace G] [CompactSpace G] (D:ActualFiniteMatrixEmbedding G)
    (H:Subgroup G) [CompactSpace H]:
    ∀ᶠ x in 𝓝 (0:actualMatrixGroupDirections D),
      actualMatrixGroupExp D x∈H ↔ x∈actualMatrixRestrictedDirections D H:=by
  let E:=actualFiniteMatrixEmbedding_restrict D H
  have hNear:=actualMatrixGroupExp_near_zero_iffDirections E.φ.range
    (actualFiniteMatrixEmbedding_valueClosed E)
  have hC:Tendsto (fun x:actualMatrixGroupDirections D=>x.val) (𝓝 0) (𝓝 (0:D.A)):=
    continuous_subtype_val.continuousAt.tendsto
  filter_upwards [hC.eventually hNear] with x hLocal
  constructor
  · intro hx
    have h:NormedSpace.exp ℝ x.val∈actualMatrixSubgroupValues E.φ.range:=by
      let g : H := ⟨actualMatrixGroupExp D x,hx⟩
      refine ⟨⟨E.φ g,⟨g,rfl⟩⟩,?_⟩
      exact actualMatrixGroupExp_value D x
    exact hLocal.mp h
  · exact actualMatrixRestrictedDirections_exp_mem D H

theorem actualMatrixRestrictedDirections_log_nearOne {G:Type*} [Group G] [TopologicalSpace G] [CompactSpace G] (D:ActualFiniteMatrixEmbedding G)
    (H:Subgroup G) [CompactSpace H]:
    ∀ᶠ g in 𝓝 (1:G),g∈H→
      actualMatrixLogGerm (D.φ g).val∈
        actualMatrixGroupDirections (actualFiniteMatrixEmbedding_restrict D H):=by
  let E:=actualFiniteMatrixEmbedding_restrict D H
  have hc:Tendsto (fun g:G=>(D.φ g).val) (𝓝 1) (𝓝 (1:D.A)):=by
    simpa [Function.comp_def] using ((Units.continuous_val.comp D.continuousφ).continuousAt (x := (1:G))).tendsto
  filter_upwards [hc.eventually (actualMatrixGroupLog_near_one_memDirections E.φ.range
    (actualFiniteMatrixEmbedding_valueClosed E))] with g hg hH
  exact hg ⟨⟨E.φ ⟨g,hH⟩,⟨⟨g,hH⟩,rfl⟩⟩,rfl⟩

end
end HomogeneousRanders
