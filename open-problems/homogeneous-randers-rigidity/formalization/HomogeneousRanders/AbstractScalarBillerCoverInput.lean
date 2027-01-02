import HomogeneousRanders.AbstractScalarCoverConnectedCentralizer
import HomogeneousRanders.AbstractActualBillerCoverInput
import HomogeneousRanders.AbstractScalarIsometryNSS
import HomogeneousRanders.AbstractActualCoverConnectedCentralizer

/-! Actual Biller data for the connected transitive deck-
centralizing isometry group of the universal cover. The action
is transported only as a topological action by the proven
sphere homeomorphism. Its compactness, faithful effective
action, Lie structure, closed stabilizer and homogeneous
quotient are genuine. The external classification table is
not built into the definition or assumed as smoothness. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
universe u v w
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  {E : Type w} [TopologicalSpace E] [T2Space E] [SimplyConnectedSpace E] [CompactSpace E]
  (p : E→M) (hLocal : IsLocalHomeomorph p)
local notation "B" => abstractPullbackFinslerAtlas A p hLocal
local notation "K" => AbstractActualIsometryGroup B
local instance abstractScalarBillerCoverInputLocalTopology : TopologicalSpace K := abstractActualIsometryTopology B
local notation "N" => abstractCoverProjectableIsometryGroup A p hLocal

theorem abstractScalarCoverBillerInput
    (G : AbstractActualCompleteFlow (AbstractAtlasGeo B)) (hn : 3≤n) (hK : AbstractAtlasScalarFlag B)
    (τTime : ℝ) (hτPos : 0<τTime)
    (hτAll : ∀ z : AbstractManifoldUnitState B,AbstractAtlasFirstConjugateAt B (fun r=>G.flow r z) τTime)
    (hp : IsCoveringMap p) (hE : ActualLocalPathBasis E) (hH : AbstractAtlasHomogeneous A)
    (C : E≃ₜ RoundSphereType n) :
    letI := abstractScalarIsometryTopologicalGroup B G hn hK τTime hτPos hτAll
    let S := Subgroup.connectedComponentOfOne N
    letI := abstractActualConjugatedSphereAction (G:=S) C
    Nonempty (ActualBillerSphereInput S n) := by
  letI := abstractScalarIsometryCompact B G hn hK τTime hτPos hτAll
  letI := abstractScalarIsometryHausdorff B hn
  letI := abstractScalarIsometryTopologicalGroup B G hn hK τTime hτPos hτAll
  letI : CompactSpace N := isCompact_iff_compactSpace.mp
    (abstractScalarCoverProjectableGroupClosed A p hLocal G hn hK τTime hτPos hτAll hp).isCompact
  letI := abstractScalarCoverProjectableGroupContinuousAction A p hLocal G hn hK τTime hτPos hτAll
  let S := Subgroup.connectedComponentOfOne N
  letI : ConnectedSpace S := actualConnectedGroup_connected
  letI : CompactSpace S := actualConnectedGroup_compact
  letI : ContinuousSMul S E := actualConnectedGroup_action_continuous
  letI : FaithfulSMul S E := by
    constructor
    intro a b he
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    ext x
    exact he x
  letI := abstractActualConjugatedSphereAction (G:=S) C
  letI := abstractActualConjugatedSphereActionContinuous (G:=S) C
  letI := abstractActualConjugatedSphereActionFaithful (G:=S) C
  have hEmb : Nonempty (ActualFiniteMatrixEmbedding.{w,0} K) :=
    abstractScalarIsometryFaithfulMatrix B G hn hK τTime hτPos hτAll
  obtain ⟨D⟩ := hEmb
  let D' : ActualFiniteMatrixEmbedding.{w,0} N := actualFiniteMatrixEmbedding_restrict D N
  obtain ⟨L⟩ := actualFiniteMatrixEmbedding_lieRecognition (actualFiniteMatrixEmbedding_restrict D' S)
  have hTrans : ∀ x y : RoundSphereType n,∃ g : S,g • x=y := by
    intro x y
    obtain ⟨g,hg⟩ := abstractScalarConnectedProjectableTransitive A p hLocal G hn hK τTime hτPos hτAll hp hE hH (C.symm x) (C.symm y)
    exact ⟨g,by change C (g.val.val.val (C.symm x))=y;rw [hg,C.apply_symm_apply]⟩
  let x := C (Classical.choice (inferInstance : Nonempty E))
  exact ⟨{
    lie := L
    x := x
    stabilizerClosed := actualActionStabilizer_closed x
    transitive := hTrans
    quotientSphere := actualCompactHomogeneousSpaceHomeomorph x hTrans
    orbitEquiv := actualCompactHomogeneousSpaceHomeomorph_mk x hTrans }⟩

end
end HomogeneousRanders
