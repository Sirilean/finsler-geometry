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
local instance : TopologicalSpace K := abstractActualIsometryTopology B

def abstractCoverProjectableIsometryGroup : Subgroup K where
  carrier := {D |
    (∀ x y,p x=p y→p (D.val x)=p (D.val y)) ∧
    (∀ x y,p x=p y→p (D.val.symm x)=p (D.val.symm y))}
  one_mem' := ⟨fun _ _ h=>h,fun _ _ h=>h⟩
  mul_mem' := by
    intro D E hD hE
    exact ⟨fun x y h=>hD.1 _ _ (hE.1 _ _ h),fun x y h=>hE.2 _ _ (hD.2 _ _ h)⟩
  inv_mem' := fun h=>⟨h.2,h.1⟩

local notation "N" => abstractCoverProjectableIsometryGroup A p hLocal

theorem abstractCoverProjectableGroupClosed
    (G : AbstractActualCompleteFlow (AbstractAtlasGeo B)) (hn : 2≤n) (hK : AbstractAtlasConstantFlag B 1)
    (hp : IsCoveringMap p) : IsClosed (N:Set K) := by
  letI := abstractActualIsometryTopologicalGroup B G hn hK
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
      isClosed_eq (hp.continuous.comp (abstractActualIsometryBaseEvaluationContinuous B hn x))
        (hp.continuous.comp (abstractActualIsometryBaseEvaluationContinuous B hn y)))))
  · exact isClosed_iInter (fun x=>isClosed_iInter (fun y=>isClosed_iInter (fun h=>
      isClosed_eq (hp.continuous.comp ((abstractActualIsometryBaseEvaluationContinuous B hn x).comp continuous_inv))
        (hp.continuous.comp ((abstractActualIsometryBaseEvaluationContinuous B hn y).comp continuous_inv)))))

theorem abstractCoverProjectableGroupTransitive
    (hp : IsCoveringMap p) (hE : ActualLocalPathBasis E) (hH : AbstractAtlasHomogeneous A) :
    ∀ x y : E,∃ D : N,D.val.val x=y := by
  have _originalCompact : CompactSpace E := inferInstance
  intro x y
  obtain ⟨D,hD⟩ := hH (p x) (p y)
  let L := actualUniversalCoverHomeomorph hp hp hE hE D.base x y hD.symm
  have hL : ∀ z,p (L z)=D.base (p z) := actualUniversalCoverHomeomorphOver hp hp hE hE D.base x y hD.symm
  have hLinv : ∀ z,p (L.symm z)=D.base.symm (p z) := by
    intro z
    apply D.base.injective
    rw [D.base.apply_symm_apply,←hL,L.apply_symm_apply]
  let W := abstractCoverActualIsometryLift A p hLocal D L hL
  let g : K := ⟨L,⟨W,rfl⟩⟩
  have hg : g∈N := by
    constructor
    · intro a b h
      change p (L a)=p (L b)
      rw [hL,hL,h]
    · intro a b h
      change p (L.symm a)=p (L.symm b)
      rw [hLinv,hLinv,h]
  exact ⟨⟨g,hg⟩,actualUniversalCoverHomeomorphBase hp hp hE hE D.base x y hD.symm⟩

theorem abstractCoverProjectableGroupLie
    (G : AbstractActualCompleteFlow (AbstractAtlasGeo B)) (hn : 2≤n) (hK : AbstractAtlasConstantFlag B 1)
    (hp : IsCoveringMap p) :
    Nonempty (ActualLieRecognition N) := by
  letI := abstractActualIsometryCompact B G hn hK
  letI := abstractActualIsometryHausdorff B hn
  letI := abstractActualIsometryTopologicalGroup B G hn hK
  letI : CompactSpace N := isCompact_iff_compactSpace.mp
    (abstractCoverProjectableGroupClosed A p hLocal G hn hK hp).isCompact
  have hEmb : Nonempty (ActualFiniteMatrixEmbedding.{w,0} K) :=
    abstractActualIsometryFaithfulMatrix B G hn hK
  obtain ⟨D⟩ := hEmb
  exact actualFiniteMatrixEmbedding_lieRecognition (actualFiniteMatrixEmbedding_restrict D N)

instance abstractCoverProjectableGroupAction : MulAction N E where
  smul := fun D x=>D.val.val x
  one_smul := by intro x;rfl
  mul_smul := by intro D E x;rfl

theorem abstractCoverProjectableGroupContinuousAction
    (G : AbstractActualCompleteFlow (AbstractAtlasGeo B)) (hn : 2≤n) (hK : AbstractAtlasConstantFlag B 1) :
    ContinuousSMul N E := by
  constructor
  exact (abstractActualIsometryGroupJointEvaluation B G hn hK).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

end
end HomogeneousRanders
