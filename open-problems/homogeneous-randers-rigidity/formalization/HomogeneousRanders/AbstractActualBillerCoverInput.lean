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
local instance : TopologicalSpace K := abstractActualIsometryTopology B
local notation "N" => abstractCoverProjectableIsometryGroup A p hLocal

def abstractActualConjugatedSphereAction {G : Type*} [Group G] [MulAction G E]
    (C : E≃ₜ RoundSphereType n) : MulAction G (RoundSphereType n) where
  smul := fun g x=>C (g • C.symm x)
  one_smul := fun x=>by
    change C ((1:G) • C.symm x)=x
    rw [one_smul,C.apply_symm_apply]
  mul_smul := fun g h x=>by
    change C ((g*h) • C.symm x)=C (g • C.symm (C (h • C.symm x)))
    rw [mul_smul,C.symm_apply_apply]

theorem abstractActualConjugatedSphereActionContinuous {G : Type*} [Group G] [TopologicalSpace G]
    [MulAction G E] [ContinuousSMul G E] (C : E≃ₜ RoundSphereType n) :
    letI := abstractActualConjugatedSphereAction (G:=G) C
    ContinuousSMul G (RoundSphereType n) := by
  have _originalT2 : T2Space E := inferInstance
  have _originalSimplyConnected : SimplyConnectedSpace E := inferInstance
  have _originalCompact : CompactSpace E := inferInstance
  letI := abstractActualConjugatedSphereAction (G:=G) C
  constructor
  exact C.continuous.comp (continuous_fst.smul (C.symm.continuous.comp continuous_snd))

theorem abstractActualConjugatedSphereActionFaithful {G : Type*} [Group G]
    [MulAction G E] [FaithfulSMul G E] (C : E≃ₜ RoundSphereType n) :
    letI := abstractActualConjugatedSphereAction (G:=G) C
    FaithfulSMul G (RoundSphereType n) := by
  have _originalT2 : T2Space E := inferInstance
  have _originalSimplyConnected : SimplyConnectedSpace E := inferInstance
  have _originalCompact : CompactSpace E := inferInstance
  letI := abstractActualConjugatedSphereAction (G:=G) C
  constructor
  intro g h he
  exact eq_of_smul_eq_smul (fun x=>C.injective (by
    have hh := he (C x)
    change C (g • C.symm (C x))=C (h • C.symm (C x)) at hh
    simpa only [C.symm_apply_apply] using hh))

theorem abstractActualCoverBillerInput
    (G : AbstractActualCompleteFlow (AbstractAtlasGeo B)) (hn : 2≤n) (hK : AbstractAtlasConstantFlag B 1)
    (hp : IsCoveringMap p) (hE : ActualLocalPathBasis E) (hH : AbstractAtlasHomogeneous A)
    (C : E≃ₜ RoundSphereType n) :
    letI := abstractActualIsometryTopologicalGroup B G hn hK
    let S := Subgroup.connectedComponentOfOne N
    letI := abstractActualConjugatedSphereAction (G:=S) C
    Nonempty (ActualBillerSphereInput S n) := by
  letI := abstractActualIsometryCompact B G hn hK
  letI := abstractActualIsometryHausdorff B hn
  letI := abstractActualIsometryTopologicalGroup B G hn hK
  letI : CompactSpace N := isCompact_iff_compactSpace.mp
    (abstractCoverProjectableGroupClosed A p hLocal G hn hK hp).isCompact
  letI := abstractCoverProjectableGroupContinuousAction A p hLocal G hn hK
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
    abstractActualIsometryFaithfulMatrix B G hn hK
  obtain ⟨D⟩ := hEmb
  let D' : ActualFiniteMatrixEmbedding.{w,0} N := actualFiniteMatrixEmbedding_restrict D N
  obtain ⟨L⟩ := actualFiniteMatrixEmbedding_lieRecognition (actualFiniteMatrixEmbedding_restrict D' S)
  have hTrans : ∀ x y : RoundSphereType n,∃ g : S,g • x=y := by
    intro x y
    obtain ⟨g,hg⟩ := abstractActualConnectedProjectableTransitive A p hLocal G hn hK hp hE hH (C.symm x) (C.symm y)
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
