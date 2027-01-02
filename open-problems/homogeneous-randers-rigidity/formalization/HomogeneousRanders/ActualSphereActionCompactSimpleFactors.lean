import HomogeneousRanders.ActualSphereActionCompactIdealDecomposition

/-! Each minimal ideal in the actual compact Lie algebra is
either a central real line or a nonabelian simple Lie
algebra. Distinct minimal ideals in the orthogonal finite
decomposition commute. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped BigOperators

section
variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]

def ActualMatrixCentralSubmodule (D:ActualFiniteMatrixEmbedding G):
    Submodule ℝ (actualMatrixGroupDirections D) where
  carrier:={x|∀ y,actualMatrixGroupBracket D x y=0}
  zero_mem':=by
    intro y
    apply Subtype.ext
    simp [actualMatrixGroupBracket]
  add_mem':=by
    intro x y hx hy z
    rw [actualMatrixGroupBracket_add_left,hx z,hy z,add_zero]
  smul_mem':=by
    intro r x hx y
    rw [actualMatrixGroupBracket_smul_left,hx y,smul_zero]

end

theorem actualMatrixCentralSubmodule_ideal {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G):
    ActualMatrixLieIdeal D (ActualMatrixCentralSubmodule D):=by
  intro x y hy
  have h:actualMatrixGroupBracket D x y=0:=by
    rw [actualMatrixGroupBracket_antisymm D x y,hy x,neg_zero]
  rw [h]
  exact (ActualMatrixCentralSubmodule D).zero_mem

theorem actualMatrixCentralLine_ideal {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G)
    {x:actualMatrixGroupDirections D} (hx:x∈ActualMatrixCentralSubmodule D):
    ActualMatrixLieIdeal D (ℝ ∙ x):=by
  intro y z hz
  obtain ⟨r,rfl⟩:=Submodule.mem_span_singleton.mp hz
  rw [actualMatrixGroupBracket_smul_right,actualMatrixGroupBracket_antisymm D y x,hx y,neg_zero,smul_zero]
  exact Submodule.zero_mem _

variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]

theorem actualMatrixMinimalIdeal_abelian_finrankOne (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) [IsProbabilityMeasure μ] [IsOpenPosMeasure μ] [IsMulLeftInvariant μ]
    {I:Submodule ℝ (actualMatrixGroupDirections D)} (hI:ActualMatrixMinimalIdeal D I)
    (hAb:∀ x∈I,∀ y∈I,actualMatrixGroupBracket D x y=0):
    Module.finrank ℝ I=1 ∧ I≤ActualMatrixCentralSubmodule D:=by
  have hc:I≤ActualMatrixCentralSubmodule D:=
    fun {x} hx=> (actualMatrixMinimalIdeal_simple_or_centralLine D μ hI).2 hAb x hx
  obtain ⟨x,hx,hx0⟩:=(Submodule.ne_bot_iff I).mp hI.1
  have hspan:(ℝ ∙ x)≤I:=(Submodule.span_singleton_le_iff_mem x I).mpr hx
  have hspan0:(ℝ ∙ x)≠⊥:=by
    intro h
    have he:x∈(⊥:Submodule ℝ (actualMatrixGroupDirections D)):=by rw [←h]; exact Submodule.mem_span_singleton_self x
    exact hx0 he
  rcases hI.2.2 (ℝ ∙ x) hspan (actualMatrixCentralLine_ideal D (hc hx)) with h|h
  · exact False.elim (hspan0 h)
  · refine ⟨?_,hc⟩
    rw [←h]
    exact finrank_span_singleton hx0

def ActualMatrixNonabelianSimpleFactor (D:ActualFiniteMatrixEmbedding G)
    (I:Submodule ℝ (actualMatrixGroupDirections D)):Prop:=
  ActualMatrixLieIdeal D I ∧ I≠⊥ ∧
    (∃ x∈I,∃ y∈I,actualMatrixGroupBracket D x y≠0) ∧
    ∀ J:Submodule ℝ (actualMatrixGroupDirections D),J≤I→
      (∀ x∈I,∀ y∈J,actualMatrixGroupBracket D x y∈J)→J=⊥∨J=I

theorem actualMatrixMinimalIdeal_factorAlternative (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) [IsProbabilityMeasure μ] [IsOpenPosMeasure μ] [IsMulLeftInvariant μ]
    {I:Submodule ℝ (actualMatrixGroupDirections D)} (hI:ActualMatrixMinimalIdeal D I):
    (Module.finrank ℝ I=1 ∧ I≤ActualMatrixCentralSubmodule D)∨
      ActualMatrixNonabelianSimpleFactor D I:=by
  by_cases hAb:∀ x∈I,∀ y∈I,actualMatrixGroupBracket D x y=0
  · exact Or.inl (actualMatrixMinimalIdeal_abelian_finrankOne D μ hI hAb)
  right
  push_neg at hAb
  exact ⟨hI.2.1,hI.1,hAb,(actualMatrixMinimalIdeal_simple_or_centralLine D μ hI).1⟩

theorem actualMatrixLie_finiteReductiveFactors (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) [IsProbabilityMeasure μ] [IsOpenPosMeasure μ] [IsMulLeftInvariant μ]:
    ∃ S:Finset (Submodule ℝ (actualMatrixGroupDirections D)),
      S.sup id=⊤ ∧
      (∀ I∈S,(Module.finrank ℝ I=1 ∧ I≤ActualMatrixCentralSubmodule D)∨
        ActualMatrixNonabelianSimpleFactor D I) ∧
      ∀ I∈S,∀ J∈S,I≠J→∀ x∈I,∀ y∈J,actualMatrixGroupBracket D x y=0:=by
  obtain ⟨S,hS,hMin,hOrth⟩:=actualMatrixIdeal_finiteOrthogonalDecomposition D μ ⊤ (actualMatrixIdeal_top D)
  refine ⟨S,hS,fun I hI=>actualMatrixMinimalIdeal_factorAlternative D μ (hMin I hI),?_⟩
  intro I hI J hJ hne x hx y hy
  have hyOrth:y∈LinearMap.BilinForm.orthogonal (actualMatrixGroupAveragedBilinear D μ) I:=by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    exact fun z hz=>hOrth I hI J hJ hne z hz y hy
  exact actualMatrixAveragedForm_orthogonal_ideals_commute D μ (hMin I hI).2.1 hx hyOrth

end
end HomogeneousRanders
