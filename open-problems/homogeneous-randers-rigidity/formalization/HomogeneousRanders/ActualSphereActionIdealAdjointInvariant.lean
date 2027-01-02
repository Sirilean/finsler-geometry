import HomogeneousRanders.ActualSphereActionExponentialGeneration

/-! Every Lie ideal of the actual connected compact matrix
group is invariant under its full adjoint representation.
Orthogonal ideal splitting makes the proof elementary:
the complementary ideals commute, so exp(I) fixes I-orthogonal
pointwise and exp(I-orthogonal) fixes I. Exponential generation
then supplies the entire connected group. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure

section
variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]

theorem actualMatrixAveragedBilinear_nondegenerate (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) [IsProbabilityMeasure μ] [IsOpenPosMeasure μ]:
    LinearMap.BilinForm.Nondegenerate (actualMatrixGroupAveragedBilinear D μ):=by
  intro x hx
  by_contra hn
  exact (actualMatrixGroupAveragedForm_pos D μ x hn).ne' (hx x)

end

theorem actualMatrixBracket_zero_commute {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G)
    {x y:actualMatrixGroupDirections D} (h:actualMatrixGroupBracket D x y=0):
    Commute x.val y.val:=by
  show x.val*y.val=y.val*x.val
  have h0:=congrArg Subtype.val h
  exact sub_eq_zero.mp h0

variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]

theorem actualMatrixIdeal_ownExp_preserves (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) [IsProbabilityMeasure μ] [IsOpenPosMeasure μ] [IsMulLeftInvariant μ]
    {I:Submodule ℝ (actualMatrixGroupDirections D)} (hI:ActualMatrixLieIdeal D I)
    {x y:actualMatrixGroupDirections D} (hx:x∈I) (hy:y∈I):
    actualMatrixGroupAd D (actualMatrixGroupExp D x) y∈I:=by
  rw [←LinearMap.BilinForm.orthogonal_orthogonal (actualMatrixAveragedBilinear_nondegenerate D μ)
    (actualMatrixAveragedForm_refl D μ) I]
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro z hz
  have hc:=actualMatrixBracket_zero_commute D
    (actualMatrixAveragedForm_orthogonal_ideals_commute D μ hI hx hz)
  have hfix:=actualMatrixGroupAd_exp_fixed D x z hc
  have hinv:=actualMatrixGroupAveragedForm_invariant D μ (actualMatrixGroupExp D x) z y
  rw [hfix] at hinv
  change actualMatrixGroupAveragedForm D μ z (actualMatrixGroupAd D (actualMatrixGroupExp D x) y)=0
  rw [hinv,actualMatrixGroupAveragedForm_symm D μ z y]
  exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hz) y hy

theorem actualMatrixIdeal_anyExp_preserves (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) [IsProbabilityMeasure μ] [IsOpenPosMeasure μ] [IsMulLeftInvariant μ]
    {I:Submodule ℝ (actualMatrixGroupDirections D)} (hI:ActualMatrixLieIdeal D I)
    (x:actualMatrixGroupDirections D) {y:actualMatrixGroupDirections D} (hy:y∈I):
    actualMatrixGroupAd D (actualMatrixGroupExp D x) y∈I:=by
  obtain ⟨u,hu,v,hv,rfl⟩:∃ u∈I,∃ v∈LinearMap.BilinForm.orthogonal (actualMatrixGroupAveragedBilinear D μ) I,x=u+v:=
    (actualMatrixAveragedForm_split_ideals D μ hI).2.2.2 x
  have huv:=actualMatrixBracket_zero_commute D
    (actualMatrixAveragedForm_orthogonal_ideals_commute D μ hI hu hv)
  have hyv:=actualMatrixBracket_zero_commute D
    (actualMatrixAveragedForm_orthogonal_ideals_commute D μ hI hy hv)
  rw [actualMatrixGroupExp_add_commute D u v huv,actualMatrixGroupAd_mul]
  change actualMatrixGroupAd D (actualMatrixGroupExp D u)
    (actualMatrixGroupAd D (actualMatrixGroupExp D v) y)∈I
  rw [actualMatrixGroupAd_exp_fixed D v y hyv.symm]
  exact actualMatrixIdeal_ownExp_preserves D μ hI hu hy

def actualMatrixGroupAdStabilizer (D:ActualFiniteMatrixEmbedding G)
    (I:Submodule ℝ (actualMatrixGroupDirections D)):Subgroup G where
  carrier:={g|(∀ x∈I,actualMatrixGroupAd D g x∈I) ∧
    (∀ x∈I,actualMatrixGroupAd D g⁻¹ x∈I)}
  one_mem':=by simp [actualMatrixGroupAd_one]
  mul_mem':=by
    intro g h hg hh
    refine ⟨?_,?_⟩
    · intro x hx
      rw [actualMatrixGroupAd_mul]
      exact hg.1 _ (hh.1 x hx)
    · intro x hx
      rw [mul_inv_rev,actualMatrixGroupAd_mul]
      exact hh.2 _ (hg.2 x hx)
  inv_mem':=by
    intro g hg
    exact ⟨hg.2,by simpa using hg.1⟩

theorem actualMatrixIdeal_fullAd_preserves [ConnectedSpace G] (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) [IsProbabilityMeasure μ] [IsOpenPosMeasure μ] [IsMulLeftInvariant μ]
    {I:Submodule ℝ (actualMatrixGroupDirections D)} (hI:ActualMatrixLieIdeal D I)
    (g:G) {x:actualMatrixGroupDirections D} (hx:x∈I):
    actualMatrixGroupAd D g x∈I:=by
  let S:=actualMatrixGroupAdStabilizer D I
  have hExp:Set.range (actualMatrixGroupExp D)⊆S:=by
    rintro _ ⟨z,rfl⟩
    refine ⟨fun y hy=>actualMatrixIdeal_anyExp_preserves D μ hI z hy,?_⟩
    intro y hy
    rw [←actualMatrixGroupExp_neg]
    exact actualMatrixIdeal_anyExp_preserves D μ hI (-z) hy
  have hs:Subgroup.closure (Set.range (actualMatrixGroupExp D))≤S:=(Subgroup.closure_le S).mpr hExp
  rw [actualMatrixGroupExp_generate D] at hs
  have hg:g∈S:=hs (Subgroup.mem_top g)
  exact hg.1 x hx

end
end HomogeneousRanders
