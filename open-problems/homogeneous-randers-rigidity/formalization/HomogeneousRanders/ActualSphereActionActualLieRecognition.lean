import HomogeneousRanders.ActualSphereActionMatrixLieGroup
import HomogeneousRanders.ActualSphereActionActualHomogeneousSpace

/-! Direct finite-dimensional smooth Lie recognition for the
genuine Finsler isometry group and its identity component.
The hypotheses are the actual unit flow and uniform short
nonconjugacy established by the geometric chain. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Topology
open scoped Manifold ContDiff

variable {G:Type*} [Group G] [TopologicalSpace G]

def actualFiniteMatrixEmbedding_restrict (D:ActualFiniteMatrixEmbedding G)
    (H:Subgroup G):ActualFiniteMatrixEmbedding H where
  A:=D.A
  φ:=D.φ.comp H.subtype
  continuousφ:=D.continuousφ.comp continuous_subtype_val
  injectiveφ:=D.injectiveφ.comp Subtype.val_injective

structure ActualLieRecognition (G:Type*) [Group G] [TopologicalSpace G] where
  E:Type*
  [normE:NormedAddCommGroup E]
  [realE:NormedSpace ℝ E]
  [finiteE:FiniteDimensional ℝ E]
  [charted:ChartedSpace E G]
  [lie:LieGroup (𝓘(ℝ,E)) ∞ G]

attribute [instance] ActualLieRecognition.normE ActualLieRecognition.realE
  ActualLieRecognition.finiteE ActualLieRecognition.charted ActualLieRecognition.lie

theorem actualFiniteMatrixEmbedding_lieRecognition [IsTopologicalGroup G]
    [CompactSpace G] (D:ActualFiniteMatrixEmbedding G):
    Nonempty (ActualLieRecognition G):=by
  obtain ⟨D⟩ := actualFiniteMatrixEmbedding_resize D
  obtain ⟨C⟩:=actualMatrixGroupChartDatum_exists D
  letI:=actualMatrixGroupChartedSpace D C
  letI:=actualMatrixGroup_lieGroup D C
  exact ⟨{E:=actualMatrixGroupDirections D}⟩

theorem actualIsometryGroup_lieRecognition {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F) (x:RoundSphereType n):
    letI:=actualIsometryGroupTopology F
    Nonempty (ActualLieRecognition (ActualFinslerIsometryGroup F)):=by
  letI:=actualIsometryGroupTopology F
  letI:=actualIsometryGroup_topological hn P hShort
  letI:=actualIsometryGroup_compact hn P hShort
  obtain ⟨D⟩:=actualIsometryGroup_finiteMatrixEmbedding.{0} hn P hShort x
  exact actualFiniteMatrixEmbedding_lieRecognition D

theorem actualIsometryGroup_connectedLieRecognition {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F) (x:RoundSphereType n):
    letI:=actualIsometryGroupTopology F
    letI:=actualIsometryGroup_topological hn P hShort
    Nonempty (ActualLieRecognition (Subgroup.connectedComponentOfOne (ActualFinslerIsometryGroup F))):=by
  letI:=actualIsometryGroupTopology F
  letI:=actualIsometryGroup_topological hn P hShort
  letI:=actualIsometryGroup_compact hn P hShort
  let H:=Subgroup.connectedComponentOfOne (ActualFinslerIsometryGroup F)
  letI:CompactSpace H:=isCompact_iff_compactSpace.mp (show IsCompact (H : Set (ActualFinslerIsometryGroup F)) from isClosed_connectedComponent.isCompact)
  obtain ⟨D⟩:=actualIsometryGroup_finiteMatrixEmbedding.{0} hn P hShort x
  exact actualFiniteMatrixEmbedding_lieRecognition (actualFiniteMatrixEmbedding_restrict D H)

end
end HomogeneousRanders
