import HomogeneousRanders.ActualSphereActionCompactIdealSplit

/-! Finite orthogonal decomposition of every actual compact
Lie ideal into minimal nonzero ideals. This is an induction on
actual finite vector-space dimension, using the previously
proved Haar-invariant ideal complements. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped BigOperators

section
variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]

def ActualMatrixMinimalIdeal (D:ActualFiniteMatrixEmbedding G)
    (I:Submodule ℝ (actualMatrixGroupDirections D)):Prop:=
  I≠⊥ ∧ ActualMatrixLieIdeal D I ∧
  ∀ J:Submodule ℝ (actualMatrixGroupDirections D),
    J≤I→ActualMatrixLieIdeal D J→J=⊥∨J=I

end

theorem actualMatrixIdeal_inf {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G)
    {I J:Submodule ℝ (actualMatrixGroupDirections D)}
    (hI:ActualMatrixLieIdeal D I) (hJ:ActualMatrixLieIdeal D J):
    ActualMatrixLieIdeal D (I⊓J):=by
  intro x y hy
  exact ⟨hI x y hy.1,hJ x y hy.2⟩

theorem actualMatrixIdeal_top {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G):
    ActualMatrixLieIdeal D ⊤:=fun _ _ _=>Submodule.mem_top

variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]

theorem actualMatrixIdeal_relativeSplit (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) [IsProbabilityMeasure μ] [IsOpenPosMeasure μ] [IsMulLeftInvariant μ]
    {I W:Submodule ℝ (actualMatrixGroupDirections D)} (hI:ActualMatrixLieIdeal D I)
    (hW:ActualMatrixLieIdeal D W) (hIW:I≤W):
    let K:=W⊓LinearMap.BilinForm.orthogonal (actualMatrixGroupAveragedBilinear D μ) I
    ActualMatrixLieIdeal D K ∧ I⊔K=W ∧ Disjoint I K:=by
  let B : LinearMap.BilinForm ℝ (actualMatrixGroupDirections D) :=actualMatrixGroupAveragedBilinear D μ
  let K:=W⊓B.orthogonal I
  have hC:=actualMatrixAveragedForm_orthogonal_compl D μ I
  refine ⟨actualMatrixIdeal_inf D hW (actualMatrixAveragedForm_orthogonal_ideal D μ hI),
    ?_,hC.disjoint.mono_right inf_le_right⟩
  apply le_antisymm (sup_le hIW inf_le_left)
  intro x hx
  have ht:x∈I⊔B.orthogonal I:=by rw [hC.sup_eq_top];exact Submodule.mem_top
  obtain ⟨u,hu,v,hv,he⟩:=Submodule.mem_sup.mp ht
  have hvW:v∈W:=by
    have hev:v=x-u:=by rw [←he];abel
    rw [hev]
    exact W.sub_mem hx (hIW hu)
  exact Submodule.mem_sup.mpr ⟨u,hu,v,⟨hvW,hv⟩,he⟩

def ActualMatrixIdealDecomposition (D:ActualFiniteMatrixEmbedding G)
    (B:LinearMap.BilinForm ℝ (actualMatrixGroupDirections D))
    (W:Submodule ℝ (actualMatrixGroupDirections D)):Prop:=
  ∃ S:Finset (Submodule ℝ (actualMatrixGroupDirections D)),
    S.sup id=W ∧ (∀ I∈S,ActualMatrixMinimalIdeal D I) ∧
    ∀ I∈S,∀ J∈S,I≠J→∀ x∈I,∀ y∈J,B x y=0

theorem actualMatrixIdeal_finiteOrthogonalDecomposition (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) [IsProbabilityMeasure μ] [IsOpenPosMeasure μ] [IsMulLeftInvariant μ]
    (W:Submodule ℝ (actualMatrixGroupDirections D)) (hW:ActualMatrixLieIdeal D W):
    ActualMatrixIdealDecomposition D (actualMatrixGroupAveragedBilinear D μ) W:=by
  classical
  let B : LinearMap.BilinForm ℝ (actualMatrixGroupDirections D) :=actualMatrixGroupAveragedBilinear D μ
  have haux:∀ n:ℕ,∀ W:Submodule ℝ (actualMatrixGroupDirections D),
      Module.finrank ℝ W=n→ActualMatrixLieIdeal D W→ActualMatrixIdealDecomposition D B W:=by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih=>
      intro W hDim hW
      by_cases h0:W=⊥
      · refine ⟨∅,?_,?_,?_⟩ <;> simp [h0]
      by_cases hMin:ActualMatrixMinimalIdeal D W
      · refine ⟨{W},?_,?_,?_⟩ <;> simp [hMin]
      have hProper:∃ J:Submodule ℝ (actualMatrixGroupDirections D),
          J≤W ∧ ActualMatrixLieIdeal D J ∧ J≠⊥ ∧ J≠W:=by
        by_contra hn
        push_neg at hn
        exact hMin ⟨h0,hW,fun J hJW hJ=>by
          by_cases hj0:J=⊥
          · exact Or.inl hj0
          · exact Or.inr (hn J hJW hJ hj0)⟩
      obtain ⟨J,hJW,hJ,hJ0,hJne⟩:=hProper
      let K:=W⊓B.orthogonal J
      obtain ⟨hK,hJK,hDisj⟩:=actualMatrixIdeal_relativeSplit D μ hJ hW hJW
      have hKW:K≤W:=inf_le_left
      have hKne:K≠W:=by
        intro h
        have he:J=⊥:=by
          apply le_bot_iff.mp
          intro x hx
          exact Submodule.disjoint_def.mp hDisj x hx (show x ∈ K from (le_of_eq h.symm : W ≤ K) (hJW hx))
        exact hJ0 he
      have hjDim:Module.finrank ℝ J<n:=by
        rw [←hDim]
        exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hJW hJne)
      have hkDim:Module.finrank ℝ K<n:=by
        rw [←hDim]
        exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hKW hKne)
      obtain ⟨S,hS,hSMin,hSOrth⟩:=ih _ hjDim J rfl hJ
      obtain ⟨T,hT,hTMin,hTOrth⟩:=ih _ hkDim K rfl hK
      have hSin:∀ I∈S,I≤J:=by
        intro I hI
        rw [←hS]
        exact Finset.le_sup (f := id) hI
      have hTin:∀ I∈T,I≤K:=by
        intro I hI
        rw [←hT]
        exact Finset.le_sup (f := id) hI
      have hCross:∀ I∈S,∀ L∈T,∀ x∈I,∀ y∈L,B x y=0:=by
        intro I hI L hL x hx y hy
        have hyK:=hTin L hL hy
        exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hyK.2) x (hSin I hI hx)
      refine ⟨S∪T,?_,?_,?_⟩
      · rw [Finset.sup_union,hS,hT,hJK]
      · intro I hI
        rcases Finset.mem_union.mp hI with hI|hI
        · exact hSMin I hI
        · exact hTMin I hI
      · intro I hI L hL hne x hx y hy
        rcases Finset.mem_union.mp hI with hI|hI <;>
          rcases Finset.mem_union.mp hL with hL|hL
        · exact hSOrth I hI L hL hne x hx y hy
        · exact hCross I hI L hL x hx y hy
        · change actualMatrixGroupAveragedForm D μ x y=0
          rw [actualMatrixGroupAveragedForm_symm D μ x y]
          exact hCross L hL I hI y hy x hx
        · exact hTOrth I hI L hL hne x hx y hy
  exact haux _ W rfl hW

theorem actualMatrixMinimalIdeal_simple_or_centralLine (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) [IsProbabilityMeasure μ] [IsOpenPosMeasure μ] [IsMulLeftInvariant μ]
    {I:Submodule ℝ (actualMatrixGroupDirections D)} (hI:ActualMatrixMinimalIdeal D I):
    (∀ J:Submodule ℝ (actualMatrixGroupDirections D),J≤I→
      (∀ x∈I,∀ y∈J,actualMatrixGroupBracket D x y∈J)→J=⊥∨J=I) ∧
    ((∀ x∈I,∀ y∈I,actualMatrixGroupBracket D x y=0)→
      ∀ x∈I,∀ y:actualMatrixGroupDirections D,actualMatrixGroupBracket D x y=0):=by
  have hsplit:=actualMatrixAveragedForm_split_ideals D μ hI.2.1
  refine ⟨?_,?_⟩
  · intro J hJI hJ
    apply hI.2.2 J hJI
    intro x y hy
    obtain ⟨u,hu,v,hv,rfl⟩:=hsplit.2.2.2 x
    rw [actualMatrixGroupBracket_add_left,actualMatrixGroupBracket_antisymm D v y,
      hsplit.2.2.1 y (hJI hy) v hv,neg_zero,add_zero]
    exact hJ u hu y hy
  · intro hAb x hx y
    obtain ⟨u,hu,v,hv,rfl⟩:=hsplit.2.2.2 y
    rw [actualMatrixGroupBracket_add_right,hAb x hx u hu,hsplit.2.2.1 x hx v hv,add_zero]

end
end HomogeneousRanders
