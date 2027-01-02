import HomogeneousRanders.ActualSphereActionOrbitDimension
import HomogeneousRanders.ActualSphereActionFreeFactorDimension

/-! Exact compatibility of Lie directions with subgroup restriction
and genuine products. Together with the orbit dimension formula
this gives sharp dimension bounds when two commuting factors act
freely. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology

def actualRestrictedDirections_equiv {G:Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (D:ActualFiniteMatrixEmbedding G) (H:Subgroup G) [CompactSpace H]:
    actualMatrixRestrictedDirections D H≃ₗ[ℝ]
      actualMatrixGroupDirections (actualFiniteMatrixEmbedding_restrict D H):=by
  let E:=actualFiniteMatrixEmbedding_restrict D H
  let f:actualMatrixRestrictedDirections D H→ₗ[ℝ]actualMatrixGroupDirections E:=
    {toFun:=fun x=>⟨x.val.val,x.property⟩
     map_add':=by intro x y;apply Subtype.ext;rfl
     map_smul':=by intro t x;apply Subtype.ext;rfl}
  refine LinearEquiv.ofBijective f ⟨?_,?_⟩
  · intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun z:actualMatrixGroupDirections E => z.val) h))
  · intro y
    have hy:y.val∈actualMatrixGroupDirections D:=by
      intro t
      let g:=actualMatrixGroupExp E (t • y)
      refine ⟨⟨D.φ g.val,⟨g.val,rfl⟩⟩,?_⟩
      exact actualMatrixGroupExp_value E (t • y)
    refine ⟨⟨⟨y.val,hy⟩,y.property⟩,?_⟩
    exact Subtype.ext rfl

variable {H K:Type*} [Group H] [Group K] [TopologicalSpace H] [TopologicalSpace K]
  [CompactSpace H] [CompactSpace K]

theorem actualProductDirection_fst_mem (D:ActualFiniteMatrixEmbedding H)
    (E:ActualFiniteMatrixEmbedding K)
    (v:actualMatrixGroupDirections (actualMatrixEmbedding_product D E)):
    v.val.1∈actualMatrixGroupDirections D:=by
  intro t
  let g:=actualMatrixGroupExp (actualMatrixEmbedding_product D E) (t • v)
  refine ⟨⟨D.φ g.1,⟨g.1,rfl⟩⟩,?_⟩
  exact (congrArg Prod.fst (actualMatrixGroupExp_value (actualMatrixEmbedding_product D E)
    (t • v))).trans (Prod.fst_exp ℝ (t • v.val))

theorem actualProductDirection_snd_mem (D:ActualFiniteMatrixEmbedding H)
    (E:ActualFiniteMatrixEmbedding K)
    (v:actualMatrixGroupDirections (actualMatrixEmbedding_product D E)):
    v.val.2∈actualMatrixGroupDirections E:=by
  intro t
  let g:=actualMatrixGroupExp (actualMatrixEmbedding_product D E) (t • v)
  refine ⟨⟨E.φ g.2,⟨g.2,rfl⟩⟩,?_⟩
  exact (congrArg Prod.snd (actualMatrixGroupExp_value (actualMatrixEmbedding_product D E)
    (t • v))).trans (Prod.snd_exp ℝ (t • v.val))

theorem actualProductDirection_pair_mem (D:ActualFiniteMatrixEmbedding H)
    (E:ActualFiniteMatrixEmbedding K)
    (u:actualMatrixGroupDirections D) (v:actualMatrixGroupDirections E):
    (u.val,v.val)∈actualMatrixGroupDirections (actualMatrixEmbedding_product D E):=by
  intro t
  let g:=actualMatrixGroupExp D (t • u)
  let h:=actualMatrixGroupExp E (t • v)
  let P:=actualMatrixEmbedding_product D E
  refine ⟨⟨P.φ (g,h),⟨(g,h),rfl⟩⟩,?_⟩
  apply Prod.ext
  · rw [Prod.fst_exp]
    exact actualMatrixGroupExp_value D (t • u)
  · rw [Prod.snd_exp]
    exact actualMatrixGroupExp_value E (t • v)

def actualProductDirection_equiv (D:ActualFiniteMatrixEmbedding H)
    (E:ActualFiniteMatrixEmbedding K):
    actualMatrixGroupDirections (actualMatrixEmbedding_product D E)≃ₗ[ℝ]
      (actualMatrixGroupDirections D×actualMatrixGroupDirections E) where
  toFun v:=⟨⟨v.val.1,actualProductDirection_fst_mem D E v⟩,
    ⟨v.val.2,actualProductDirection_snd_mem D E v⟩⟩
  invFun p:=⟨(p.1.val,p.2.val),actualProductDirection_pair_mem D E p.1 p.2⟩
  left_inv v:=Subtype.ext (Prod.eta _)
  right_inv p:=Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  map_add':=by intro v w;apply Prod.ext <;> apply Subtype.ext <;> rfl
  map_smul':=by intro t v;apply Prod.ext <;> apply Subtype.ext <;> rfl

theorem actualProductDirection_finrank (D:ActualFiniteMatrixEmbedding H)
    (E:ActualFiniteMatrixEmbedding K):
    Module.finrank ℝ (actualMatrixGroupDirections (actualMatrixEmbedding_product D E))=
      Module.finrank ℝ (actualMatrixGroupDirections D)+Module.finrank ℝ (actualMatrixGroupDirections E):=by
  rw [←Module.finrank_prod]
  exact (actualProductDirection_equiv D E).finrank_eq

theorem actualProductDirections_freeStabilizer_dimensionBounds
    (D:ActualFiniteMatrixEmbedding H) (E:ActualFiniteMatrixEmbedding K)
    (S:Subgroup (H×K)) [CompactSpace S]
    (hf:Function.Injective (fun s:S=>s.val.1))
    (hg:Function.Injective (fun s:S=>s.val.2))
    (n:ℕ)
    (hDim:Module.finrank ℝ (actualMatrixGroupDirections (actualMatrixEmbedding_product D E))=
      n+Module.finrank ℝ (actualMatrixRestrictedDirections (actualMatrixEmbedding_product D E) S)):
    max (Module.finrank ℝ (actualMatrixGroupDirections D))
      (Module.finrank ℝ (actualMatrixGroupDirections E))≤n ∧
      n≤Module.finrank ℝ (actualMatrixGroupDirections D)+
        Module.finrank ℝ (actualMatrixGroupDirections E):=by
  have hs:Module.finrank ℝ (actualMatrixRestrictedDirections (actualMatrixEmbedding_product D E) S)=
      Module.finrank ℝ (actualMatrixGroupDirections (actualMatrixEmbedding_productSubgroup D E S)):=
    (actualRestrictedDirections_equiv (actualMatrixEmbedding_product D E) S).finrank_eq
  rw [actualProductDirection_finrank D E,hs] at hDim
  have hb:=actualProductSubgroupDirections_dimensionBound D E S hf hg
  rw [le_min_iff] at hb
  refine ⟨max_le ?_ ?_,?_⟩ <;> omega

end
end HomogeneousRanders
