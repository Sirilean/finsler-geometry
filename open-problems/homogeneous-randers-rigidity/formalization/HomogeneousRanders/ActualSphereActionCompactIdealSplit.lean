import HomogeneousRanders.ActualSphereActionInvariantFormDerivative
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! Every ideal of the actual compact Lie algebra has a
positive-definite orthogonal ideal complement. The two ideals
commute, by the actual invariant form and the associative
commutator. This is the basic reductive splitting theorem,
without any classification of compact simple Lie algebras. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped BigOperators

section
variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]

def ActualMatrixLieIdeal (D:ActualFiniteMatrixEmbedding G)
    (I:Submodule ℝ (actualMatrixGroupDirections D)):Prop:=
  ∀ x y:actualMatrixGroupDirections D,y∈I→actualMatrixGroupBracket D x y∈I

end

theorem actualMatrixGroupBracket_antisymm {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G)
    (x y:actualMatrixGroupDirections D):
    actualMatrixGroupBracket D x y= -actualMatrixGroupBracket D y x:=by
  apply Subtype.ext
  change x.val*y.val-y.val*x.val=-(y.val*x.val-x.val*y.val)
  abel

theorem actualMatrixGroupBracket_add_left {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G)
    (x y z:actualMatrixGroupDirections D):
    actualMatrixGroupBracket D (x+y) z=
      actualMatrixGroupBracket D x z+actualMatrixGroupBracket D y z:=by
  apply Subtype.ext
  change (x.val+y.val)*z.val-z.val*(x.val+y.val)=
    (x.val*z.val-z.val*x.val)+(y.val*z.val-z.val*y.val)
  rw [add_mul,mul_add]
  abel

theorem actualMatrixGroupBracket_add_right {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G)
    (x y z:actualMatrixGroupDirections D):
    actualMatrixGroupBracket D x (y+z)=
      actualMatrixGroupBracket D x y+actualMatrixGroupBracket D x z:=by
  apply Subtype.ext
  change x.val*(y.val+z.val)-(y.val+z.val)*x.val=
    (x.val*y.val-y.val*x.val)+(x.val*z.val-z.val*x.val)
  rw [mul_add,add_mul]
  abel

theorem actualMatrixGroupBracket_smul_left {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G)
    (r:ℝ) (x y:actualMatrixGroupDirections D):
    actualMatrixGroupBracket D (r • x) y=r • actualMatrixGroupBracket D x y:=by
  apply Subtype.ext
  change (r • x.val)*y.val-y.val*(r • x.val)=r • (x.val*y.val-y.val*x.val)
  rw [smul_mul_assoc,mul_smul_comm,smul_sub]

theorem actualMatrixGroupBracket_smul_right {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G)
    (r:ℝ) (x y:actualMatrixGroupDirections D):
    actualMatrixGroupBracket D x (r • y)=r • actualMatrixGroupBracket D x y:=by
  apply Subtype.ext
  change x.val*(r • y.val)-(r • y.val)*x.val=r • (x.val*y.val-y.val*x.val)
  rw [smul_mul_assoc,mul_smul_comm,smul_sub]

theorem actualMatrixAveragedForm_refl {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) [IsFiniteMeasure μ]:
    (actualMatrixGroupAveragedBilinear D μ).IsRefl:=by
  intro x y h
  change actualMatrixGroupAveragedForm D μ y x = 0
  rw [actualMatrixGroupAveragedForm_symm D μ y x]
  exact h

theorem actualMatrixAveragedForm_orthogonal_compl {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) [IsProbabilityMeasure μ] [IsOpenPosMeasure μ]
    (I:Submodule ℝ (actualMatrixGroupDirections D)):
    IsCompl I (LinearMap.BilinForm.orthogonal (actualMatrixGroupAveragedBilinear D μ) I):=by
  let B : LinearMap.BilinForm ℝ (actualMatrixGroupDirections D) := actualMatrixGroupAveragedBilinear D μ
  apply B.isCompl_orthogonal_of_restrict_nondegenerate (actualMatrixAveragedForm_refl D μ)
  intro x hx
  by_contra hn
  have hnx:x.val≠0:=fun he=>hn (Subtype.ext he)
  have hpos:=actualMatrixGroupAveragedForm_pos D μ x.val hnx
  have hz:=hx x
  change actualMatrixGroupAveragedForm D μ x.val x.val=0 at hz
  exact hpos.ne' hz

theorem actualMatrixAveragedForm_orthogonal_ideal {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) [IsFiniteMeasure μ] [IsMulLeftInvariant μ]
    {I:Submodule ℝ (actualMatrixGroupDirections D)} (hI:ActualMatrixLieIdeal D I):
    ActualMatrixLieIdeal D (LinearMap.BilinForm.orthogonal (actualMatrixGroupAveragedBilinear D μ) I):=by
  intro x y hy
  let B : LinearMap.BilinForm ℝ (actualMatrixGroupDirections D) := actualMatrixGroupAveragedBilinear D μ
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hy ⊢
  intro z hz
  have h:=actualMatrixGroupAveragedForm_infinitesimalInvariant D μ x z y
  have hi:B (actualMatrixGroupBracket D x z) y=0:=hy _ (hI x z hz)
  change actualMatrixGroupAveragedForm D μ (actualMatrixGroupBracket D x z) y=0 at hi
  change actualMatrixGroupAveragedForm D μ z (actualMatrixGroupBracket D x y)=0
  linarith

theorem actualMatrixAveragedForm_orthogonal_ideals_commute {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) [IsProbabilityMeasure μ] [IsOpenPosMeasure μ] [IsMulLeftInvariant μ]
    {I:Submodule ℝ (actualMatrixGroupDirections D)} (hI:ActualMatrixLieIdeal D I)
    {x y:actualMatrixGroupDirections D} (hx:x∈I)
    (hy:y∈LinearMap.BilinForm.orthogonal (actualMatrixGroupAveragedBilinear D μ) I):
    actualMatrixGroupBracket D x y=0:=by
  let B : LinearMap.BilinForm ℝ (actualMatrixGroupDirections D) := actualMatrixGroupAveragedBilinear D μ
  have hi:actualMatrixGroupBracket D x y∈I:=by
    rw [actualMatrixGroupBracket_antisymm D x y]
    exact I.neg_mem (hI y x hx)
  have hj:actualMatrixGroupBracket D x y∈B.orthogonal I:=
    actualMatrixAveragedForm_orthogonal_ideal D μ hI x y hy
  exact Submodule.disjoint_def.mp (actualMatrixAveragedForm_orthogonal_compl D μ I).disjoint _ hi hj

theorem actualMatrixAveragedForm_split_ideals {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) [IsProbabilityMeasure μ] [IsOpenPosMeasure μ] [IsMulLeftInvariant μ]
    {I:Submodule ℝ (actualMatrixGroupDirections D)} (hI:ActualMatrixLieIdeal D I):
    let J:=LinearMap.BilinForm.orthogonal (actualMatrixGroupAveragedBilinear D μ) I
    ActualMatrixLieIdeal D J ∧ IsCompl I J ∧
      (∀ x∈I,∀ y∈J,actualMatrixGroupBracket D x y=0) ∧
      ∀ x,∃ u∈I,∃ v∈J,x=u+v:=by
  dsimp
  have hC:=actualMatrixAveragedForm_orthogonal_compl D μ I
  refine ⟨actualMatrixAveragedForm_orthogonal_ideal D μ hI,hC,
    fun x hx y hy=>actualMatrixAveragedForm_orthogonal_ideals_commute D μ hI hx hy,?_⟩
  intro x
  have he:x∈I⊔LinearMap.BilinForm.orthogonal (actualMatrixGroupAveragedBilinear D μ) I:=by
    rw [hC.sup_eq_top];exact Submodule.mem_top
  obtain ⟨u,hu,v,hv,he⟩:=Submodule.mem_sup.mp he
  exact ⟨u,hu,v,hv,he.symm⟩

end
end HomogeneousRanders
