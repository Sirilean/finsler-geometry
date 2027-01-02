import HomogeneousRanders.ActualSphereActionProductMatrixEmbedding

/-! An injective projection of an actual compact matrix
subgroup induces an injective linear projection of the
exponential direction spaces. Thus when two factors act
freely, their product stabilizer's dimension is bounded by
each factor dimension. No differentiability of an abstract
group homomorphism is assumed. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology

variable {H K:Type*} [Group H] [Group K] [TopologicalSpace H] [TopologicalSpace K]
  [CompactSpace H] [CompactSpace K]

theorem actualProductSubgroupDirections_fstInjective
    (D:ActualFiniteMatrixEmbedding H) (E:ActualFiniteMatrixEmbedding K)
    (S:Subgroup (H×K)) [CompactSpace S]
    (hf:Function.Injective (fun s:S=>s.val.1)):
    Function.Injective (actualProductSubgroupDirections_fst D E S):=by
  apply LinearMap.ker_eq_bot.mp
  apply le_bot_iff.mp
  intro x hx
  let C:=actualMatrixEmbedding_productSubgroup D E S
  have hx0:x.val.1=0:=congrArg Subtype.val hx
  have he:∀ t:ℝ,actualMatrixGroupExp C (t • x)=1:=by
    intro t
    apply hf
    apply D.injectiveφ
    apply Units.ext
    rw [actualProductSubgroupExp_fst_value D E S (t • x)]
    change NormedSpace.exp ℝ (t • x.val.1)=(D.φ 1).val
    rw [hx0,smul_zero,NormedSpace.exp_zero,map_one]
    rfl
  have hExp:(fun t:ℝ=>NormedSpace.exp ℝ (t • x.val))=(fun _:ℝ=>(1:C.A)):=by
    funext t
    have ht:=actualMatrixGroupExp_value C (t • x)
    rw [he t,map_one] at ht
    exact ht.symm
  have hd:=actualMatrixExpCurve_derivative x.val
  rw [hExp] at hd
  have hv:x.val=0:=hd.unique (hasDerivAt_const _ _)
  exact Subtype.ext hv

theorem actualProductSubgroupDirections_sndInjective
    (D:ActualFiniteMatrixEmbedding H) (E:ActualFiniteMatrixEmbedding K)
    (S:Subgroup (H×K)) [CompactSpace S]
    (hf:Function.Injective (fun s:S=>s.val.2)):
    Function.Injective (actualProductSubgroupDirections_snd D E S):=by
  apply LinearMap.ker_eq_bot.mp
  apply le_bot_iff.mp
  intro x hx
  let C:=actualMatrixEmbedding_productSubgroup D E S
  have hx0:x.val.2=0:=congrArg Subtype.val hx
  have he:∀ t:ℝ,actualMatrixGroupExp C (t • x)=1:=by
    intro t
    apply hf
    apply E.injectiveφ
    apply Units.ext
    rw [actualProductSubgroupExp_snd_value D E S (t • x)]
    change NormedSpace.exp ℝ (t • x.val.2)=(E.φ 1).val
    rw [hx0,smul_zero,NormedSpace.exp_zero,map_one]
    rfl
  have hExp:(fun t:ℝ=>NormedSpace.exp ℝ (t • x.val))=(fun _:ℝ=>(1:C.A)):=by
    funext t
    have ht:=actualMatrixGroupExp_value C (t • x)
    rw [he t,map_one] at ht
    exact ht.symm
  have hd:=actualMatrixExpCurve_derivative x.val
  rw [hExp] at hd
  have hv:x.val=0:=hd.unique (hasDerivAt_const _ _)
  exact Subtype.ext hv

theorem actualProductSubgroupDirections_dimensionBound
    (D:ActualFiniteMatrixEmbedding H) (E:ActualFiniteMatrixEmbedding K)
    (S:Subgroup (H×K)) [CompactSpace S]
    (hf:Function.Injective (fun s:S=>s.val.1)) (hg:Function.Injective (fun s:S=>s.val.2)):
    Module.finrank ℝ (actualMatrixGroupDirections (actualMatrixEmbedding_productSubgroup D E S))≤
      min (Module.finrank ℝ (actualMatrixGroupDirections D))
        (Module.finrank ℝ (actualMatrixGroupDirections E)):=by
  apply le_min
  · exact LinearMap.finrank_le_finrank_of_injective
      (actualProductSubgroupDirections_fstInjective D E S hf)
  · exact LinearMap.finrank_le_finrank_of_injective
      (actualProductSubgroupDirections_sndInjective D E S hg)

theorem actualFreeFactorStabilizer_dimensionBound
    {G X:Type*} [Group G] [MulAction G X] [TopologicalSpace G]
    (H K:Subgroup G) [CompactSpace H] [CompactSpace K]
    (hc:∀ h∈H,∀ k∈K,Commute h k) (x:X)
    [CompactSpace (actualCommutingProductStabilizer H K hc x)]
    (D:ActualFiniteMatrixEmbedding H) (E:ActualFiniteMatrixEmbedding K)
    (hHFree:∀ h∈H,h • x=x→h=1) (hKFree:∀ k∈K,k • x=x→k=1):
    Module.finrank ℝ (actualMatrixGroupDirections
      (actualMatrixEmbedding_productSubgroup D E (actualCommutingProductStabilizer H K hc x)))≤
    min (Module.finrank ℝ (actualMatrixGroupDirections D))
      (Module.finrank ℝ (actualMatrixGroupDirections E)):=
  actualProductSubgroupDirections_dimensionBound D E _
    (actualCommutingProductStabilizer_fstInjective H K hc x hKFree)
    (actualCommutingProductStabilizer_sndInjective H K hc x hHFree)

end
end HomogeneousRanders
