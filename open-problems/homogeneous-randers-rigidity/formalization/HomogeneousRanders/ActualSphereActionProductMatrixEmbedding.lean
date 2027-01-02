import HomogeneousRanders.ActualSphereActionFreeFactorStabilizer

/-! Product faithful matrix embeddings and their restrictions
to a subgroup. The actual exponential direction spaces map
to those of each factor, with coordinate projections as
linear maps. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology

def actualPairUnits {A B:Type*} [Monoid A] [Monoid B]:(Aˣ×Bˣ)→*(A×B)ˣ where
  toFun u:=
    {val:=(u.1.val,u.2.val)
     inv:=((u.1⁻¹).val,(u.2⁻¹).val)
     val_inv:=by simp
     inv_val:=by simp}
  map_one':=by apply Units.ext;rfl
  map_mul':=by intro u v;apply Units.ext;rfl

theorem actualPairUnits_injective {A B:Type*} [Monoid A] [Monoid B]:
    Function.Injective (actualPairUnits (A:=A) (B:=B)):=by
  intro u v h
  have he:=congrArg Units.val h
  exact Prod.ext (Units.ext (congrArg Prod.fst he)) (Units.ext (congrArg Prod.snd he))

theorem actualPairUnits_continuous {A B:Type*} [Monoid A] [Monoid B]
    [TopologicalSpace A] [TopologicalSpace B]:Continuous (actualPairUnits (A:=A) (B:=B)):=by
  apply Units.continuous_iff.mpr
  exact ⟨(Units.continuous_val.comp continuous_fst).prodMk (Units.continuous_val.comp continuous_snd),
    (Units.continuous_coe_inv.comp continuous_fst).prodMk
      (Units.continuous_coe_inv.comp continuous_snd)⟩

variable {H K:Type*} [Group H] [Group K] [TopologicalSpace H] [TopologicalSpace K]

def actualMatrixEmbedding_product (D:ActualFiniteMatrixEmbedding H) (E:ActualFiniteMatrixEmbedding K):
    ActualFiniteMatrixEmbedding (H×K) where
  A:=D.A×E.A
  φ:=actualPairUnits.comp (D.φ.prodMap E.φ)
  continuousφ:=actualPairUnits_continuous.comp
    ((D.continuousφ.comp continuous_fst).prodMk (E.continuousφ.comp continuous_snd))
  injectiveφ:=actualPairUnits_injective.comp (fun _ _ h=>Prod.ext
    (D.injectiveφ (congrArg Prod.fst h)) (E.injectiveφ (congrArg Prod.snd h)))

def actualMatrixEmbedding_productSubgroup (D:ActualFiniteMatrixEmbedding H) (E:ActualFiniteMatrixEmbedding K)
    (S:Subgroup (H×K)):ActualFiniteMatrixEmbedding S:=
  actualFiniteMatrixEmbedding_restrict (actualMatrixEmbedding_product D E) S


theorem actualProductSubgroupExp_fst_value [CompactSpace H] [CompactSpace K] (D:ActualFiniteMatrixEmbedding H) (E:ActualFiniteMatrixEmbedding K)
    (S:Subgroup (H×K)) [CompactSpace S]
    (x:actualMatrixGroupDirections (actualMatrixEmbedding_productSubgroup D E S)):
    (D.φ ((actualMatrixGroupExp (actualMatrixEmbedding_productSubgroup D E S) x).val.1)).val=
      NormedSpace.exp ℝ x.val.1:=by
  have h:=actualMatrixGroupExp_value (actualMatrixEmbedding_productSubgroup D E S) x
  exact (congrArg Prod.fst h).trans (Prod.fst_exp ℝ x.val)

theorem actualProductSubgroupExp_snd_value [CompactSpace H] [CompactSpace K] (D:ActualFiniteMatrixEmbedding H) (E:ActualFiniteMatrixEmbedding K)
    (S:Subgroup (H×K)) [CompactSpace S]
    (x:actualMatrixGroupDirections (actualMatrixEmbedding_productSubgroup D E S)):
    (E.φ ((actualMatrixGroupExp (actualMatrixEmbedding_productSubgroup D E S) x).val.2)).val=
      NormedSpace.exp ℝ x.val.2:=by
  have h:=actualMatrixGroupExp_value (actualMatrixEmbedding_productSubgroup D E S) x
  exact (congrArg Prod.snd h).trans (Prod.snd_exp ℝ x.val)

variable [CompactSpace H] [CompactSpace K]

def actualProductSubgroupDirections_fst (D:ActualFiniteMatrixEmbedding H) (E:ActualFiniteMatrixEmbedding K)
    (S:Subgroup (H×K)) [CompactSpace S]:
    actualMatrixGroupDirections (actualMatrixEmbedding_productSubgroup D E S)→ₗ[ℝ]
      actualMatrixGroupDirections D where
  toFun x:=⟨x.val.1,by
    intro t
    let g:=actualMatrixGroupExp (actualMatrixEmbedding_productSubgroup D E S) (t • x)
    refine ⟨⟨D.φ g.val.1,⟨g.val.1,rfl⟩⟩,?_⟩
    exact actualProductSubgroupExp_fst_value D E S (t • x)⟩
  map_add':=by intro x y;apply Subtype.ext;rfl
  map_smul':=by intro r x;apply Subtype.ext;rfl

def actualProductSubgroupDirections_snd (D:ActualFiniteMatrixEmbedding H) (E:ActualFiniteMatrixEmbedding K)
    (S:Subgroup (H×K)) [CompactSpace S]:
    actualMatrixGroupDirections (actualMatrixEmbedding_productSubgroup D E S)→ₗ[ℝ]
      actualMatrixGroupDirections E where
  toFun x:=⟨x.val.2,by
    intro t
    let g:=actualMatrixGroupExp (actualMatrixEmbedding_productSubgroup D E S) (t • x)
    refine ⟨⟨E.φ g.val.2,⟨g.val.2,rfl⟩⟩,?_⟩
    exact actualProductSubgroupExp_snd_value D E S (t • x)⟩
  map_add':=by intro x y;apply Subtype.ext;rfl
  map_smul':=by intro r x;apply Subtype.ext;rfl

end
end HomogeneousRanders
