import HomogeneousRanders.AbstractActualCoverProjectableGroup
import HomogeneousRanders.AbstractScalarIsometryNSS
import HomogeneousRanders.AbstractActualIsometryNSS
import HomogeneousRanders.ActualCoverNormalizer
import HomogeneousRanders.ActualSphereActionConnectedReduction

/-! The genuine subgroup of isometries of the simply connected
cover that preserves the downstairs fibre equivalence in both
directions is closed, compact, and transitive: any downstairs
isometry lifts through arbitrary prescribed starting and
ending fibre points, and is a genuine pulled-back isometry.
Its Lie recognition is inherited from the actual faithful
matrix representation. This avoids assuming a Lie structure
for the downstairs isometry group. -/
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
local instance abstractScalarCoverProjectableGroupLocalTopology : TopologicalSpace K := abstractActualIsometryTopology B

local notation "N" => abstractCoverProjectableIsometryGroup A p hLocal

theorem abstractScalarCoverProjectableGroupClosed
    (G : AbstractActualCompleteFlow (AbstractAtlasGeo B)) (hn : 3≤n) (hK : AbstractAtlasScalarFlag B)
    (τTime : ℝ) (hτPos : 0<τTime)
    (hτAll : ∀ z : AbstractManifoldUnitState B,AbstractAtlasFirstConjugateAt B (fun r=>G.flow r z) τTime)
    (hp : IsCoveringMap p) : IsClosed (N:Set K) := by
  letI := abstractScalarIsometryTopologicalGroup B G hn hK τTime hτPos hτAll
  have hEq : (N:Set K)=
      (⋂ x : E,⋂ y : E,⋂ h : p x=p y,
        {D : K|p (D.val x)=p (D.val y)}) ∩
      (⋂ x : E,⋂ y : E,⋂ h : p x=p y,
        {D : K|p ((D⁻¹).val x)=p ((D⁻¹).val y)}) := by
    ext D
    simp [abstractCoverProjectableIsometryGroup]
    intro _
    rfl
  rw [hEq]
  apply IsClosed.inter
  · exact isClosed_iInter (fun x=>isClosed_iInter (fun y=>isClosed_iInter (fun h=>
      isClosed_eq (hp.continuous.comp (abstractScalarIsometryBaseEvaluationContinuous B hn x))
        (hp.continuous.comp (abstractScalarIsometryBaseEvaluationContinuous B hn y)))))
  · exact isClosed_iInter (fun x=>isClosed_iInter (fun y=>isClosed_iInter (fun h=>
      isClosed_eq (hp.continuous.comp ((abstractScalarIsometryBaseEvaluationContinuous B hn x).comp continuous_inv))
        (hp.continuous.comp ((abstractScalarIsometryBaseEvaluationContinuous B hn y).comp continuous_inv)))))

theorem abstractScalarCoverProjectableGroupLie
    (G : AbstractActualCompleteFlow (AbstractAtlasGeo B)) (hn : 3≤n) (hK : AbstractAtlasScalarFlag B)
    (τTime : ℝ) (hτPos : 0<τTime)
    (hτAll : ∀ z : AbstractManifoldUnitState B,AbstractAtlasFirstConjugateAt B (fun r=>G.flow r z) τTime)
    (hp : IsCoveringMap p) :
    Nonempty (ActualLieRecognition N) := by
  letI := abstractScalarIsometryCompact B G hn hK τTime hτPos hτAll
  letI := abstractScalarIsometryHausdorff B hn
  letI := abstractScalarIsometryTopologicalGroup B G hn hK τTime hτPos hτAll
  letI : CompactSpace N := isCompact_iff_compactSpace.mp
    (abstractScalarCoverProjectableGroupClosed A p hLocal G hn hK τTime hτPos hτAll hp).isCompact
  have hEmb : Nonempty (ActualFiniteMatrixEmbedding.{w,0} K) :=
    abstractScalarIsometryFaithfulMatrix B G hn hK τTime hτPos hτAll
  obtain ⟨D⟩ := hEmb
  exact actualFiniteMatrixEmbedding_lieRecognition (actualFiniteMatrixEmbedding_restrict D N)

theorem abstractScalarCoverProjectableGroupContinuousAction
    (G : AbstractActualCompleteFlow (AbstractAtlasGeo B)) (hn : 3≤n) (hK : AbstractAtlasScalarFlag B)
    (τTime : ℝ) (hτPos : 0<τTime)
    (hτAll : ∀ z : AbstractManifoldUnitState B,AbstractAtlasFirstConjugateAt B (fun r=>G.flow r z) τTime) :
    ContinuousSMul N E := by
  constructor
  exact (abstractScalarIsometryGroupJointEvaluation B G hn hK τTime hτPos hτAll).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

end
end HomogeneousRanders
