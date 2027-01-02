import HomogeneousRanders.ActualSphereActionIdealGroupProduct

/-! The finite actual compact Lie algebra reductive
decomposition integrates to a finite generating family
of pairwise commuting connected closed normal subgroups.
The central-line/simple-factor classification is retained
at the Lie-algebra level; no unproved assertion about
almost simplicity of the closures is inserted. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped BigOperators

section
variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]

def actualMatrixBracketMap (D:ActualFiniteMatrixEmbedding G) (x:actualMatrixGroupDirections D):
    actualMatrixGroupDirections D→ₗ[ℝ]actualMatrixGroupDirections D where
  toFun:=actualMatrixGroupBracket D x
  map_add':=actualMatrixGroupBracket_add_right D x
  map_smul':=fun r y=>actualMatrixGroupBracket_smul_right D r x y

end

theorem actualMatrixIdealExpGroup_bot {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G):
    actualMatrixIdealExpGroup D ⊥=⊥:=by
  unfold actualMatrixIdealExpGroup
  have hzero : ((⊥ : Submodule ℝ (actualMatrixGroupDirections D)) : Set (actualMatrixGroupDirections D)) = {0} := by ext x; simp
  rw [hzero,Set.image_singleton,actualMatrixGroupExp_zero,Subgroup.closure_singleton_one]

theorem actualMatrixIdealExpGroup_finsetSup {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G)
    (S:Finset (Submodule ℝ (actualMatrixGroupDirections D)))
    (hPair:∀ I∈S,∀ J∈S,I≠J→∀ x∈I,∀ y∈J,actualMatrixGroupBracket D x y=0):
    actualMatrixIdealExpGroup D (S.sup id)=S.sup (actualMatrixIdealExpGroup D):=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp [actualMatrixIdealExpGroup_bot]
  | insert I S hI ih=>
    rw [Finset.sup_insert,Finset.sup_insert,id_eq]
    have hComm:∀ x∈I,∀ y∈S.sup id,actualMatrixGroupBracket D x y=0:=by
      intro x hx y hy
      have hKer:S.sup id≤LinearMap.ker (actualMatrixBracketMap D x):=by
        apply Finset.sup_le
        intro J hJ z hz
        exact hPair I (Finset.mem_insert_self I S) J (Finset.mem_insert_of_mem hJ)
          (fun h=>hI (h.symm ▸ hJ)) x hx z hz
      exact hKer hy
    rw [actualMatrixIdealExpGroup_sup_commuting D hComm,ih]
    exact fun J hJ K hK hne=>hPair J (Finset.mem_insert_of_mem hJ) K (Finset.mem_insert_of_mem hK) hne

theorem actualMatrixLie_finiteClosedNormalFactors {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [ConnectedSpace G]
    (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) [IsProbabilityMeasure μ] [IsOpenPosMeasure μ] [IsMulLeftInvariant μ]:
    ∃ S:Finset (Submodule ℝ (actualMatrixGroupDirections D)),
      S.sup id=⊤ ∧
      (∀ I∈S, (Module.finrank ℝ I=1 ∧ I≤ActualMatrixCentralSubmodule D)∨
        ActualMatrixNonabelianSimpleFactor D I) ∧
      (∀ I∈S,(actualMatrixIdealClosedGroup D I).Normal ∧
        IsConnected ((actualMatrixIdealClosedGroup D I):Set G) ∧
        IsClosed ((actualMatrixIdealClosedGroup D I):Set G)) ∧
      (∀ I∈S,∀ J∈S,I≠J→∀ g∈actualMatrixIdealClosedGroup D I,
        ∀ h∈actualMatrixIdealClosedGroup D J,Commute g h) ∧
      S.sup (actualMatrixIdealClosedGroup D)=⊤:=by
  obtain ⟨S,hSup,hFactors,hPair⟩:=actualMatrixLie_finiteReductiveFactors D μ
  refine ⟨S,hSup,hFactors,?_,?_,?_⟩
  · intro I hI
    have hIdeal:ActualMatrixLieIdeal D I:=by
      rcases hFactors I hI with h|h
      · intro x y hy
        have h0:actualMatrixGroupBracket D y x=0:=h.2 hy x
        rw [actualMatrixGroupBracket_antisymm D x y,h0,neg_zero]
        exact I.zero_mem
      · exact h.1
    exact ⟨actualMatrixIdealClosedGroup_normal D μ hIdeal,
      actualMatrixIdealClosedGroup_connected D I,
      (actualMatrixIdealExpGroup D I).isClosed_topologicalClosure⟩
  · intro I hI J hJ hneq g hg h hh
    exact actualMatrixIdealClosedGroups_commute D (hPair I hI J hJ hneq) hg hh
  · have hExp:=actualMatrixIdealExpGroup_finsetSup D S hPair
    rw [hSup,actualMatrixIdealExpGroup_top D] at hExp
    apply top_le_iff.mp
    rw [hExp]
    exact Finset.sup_mono_fun fun I hI=>Subgroup.le_topologicalClosure _

end
end HomogeneousRanders
