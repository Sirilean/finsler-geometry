import HomogeneousRanders.AbstractScalarCoverProjectableGroup
import HomogeneousRanders.AbstractActualCoverConnectedCentralizer
import HomogeneousRanders.AbstractScalarIsometryNSS
import HomogeneousRanders.AbstractActualCoverProjectableGroup
import HomogeneousRanders.ActualSphereActionBillerHypotheses

/-! The connected component of the genuine compact projectable
cover isometry group is transitive and centralizes the finite
deck group. Its orbit quotient is the true topological sphere,
providing the exact classical standard-action classification
input (connected compact effective Lie action). -/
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
local instance scalarConnectedCentralizerTopology : TopologicalSpace K := abstractActualIsometryTopology B
local notation "N" => abstractCoverProjectableIsometryGroup A p hLocal

theorem abstractScalarConnectedProjectableTransitive
    (G : AbstractActualCompleteFlow (AbstractAtlasGeo B)) (hn : 3≤n) (hK : AbstractAtlasScalarFlag B)
    (τTime : ℝ) (hτPos : 0<τTime)
    (hτAll : ∀ z : AbstractManifoldUnitState B,AbstractAtlasFirstConjugateAt B (fun r=>G.flow r z) τTime)
    (hp : IsCoveringMap p) (hE : ActualLocalPathBasis E) (hH : AbstractAtlasHomogeneous A) :
    letI := abstractScalarIsometryTopologicalGroup B G hn hK τTime hτPos hτAll
    ∀ x y : E,∃ D : Subgroup.connectedComponentOfOne N,D.val.val.val x=y := by
  letI := abstractScalarIsometryCompact B G hn hK τTime hτPos hτAll
  letI := abstractScalarIsometryHausdorff B hn
  letI := abstractScalarIsometryTopologicalGroup B G hn hK τTime hτPos hτAll
  letI : CompactSpace N := isCompact_iff_compactSpace.mp
    (abstractScalarCoverProjectableGroupClosed A p hLocal G hn hK τTime hτPos hτAll hp).isCompact
  letI := abstractScalarCoverProjectableGroupContinuousAction A p hLocal G hn hK τTime hτPos hτAll
  have hLie : Nonempty (ActualLieRecognition.{w,0} N) :=
    abstractScalarCoverProjectableGroupLie A p hLocal G hn hK τTime hτPos hτAll hp
  obtain ⟨L⟩ := hLie
  letI : NormedAddCommGroup L.E := L.normE
  letI : NormedSpace ℝ L.E := L.realE
  letI : ChartedSpace L.E N := L.charted
  letI : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace L.E N
  exact actualIdentityComponentSubgroupTransitive (abstractCoverProjectableGroupTransitive A p hLocal hp hE hH)

theorem abstractScalarConnectedProjectableCentralizesDeck
    (G : AbstractActualCompleteFlow (AbstractAtlasGeo B)) (hn : 3≤n) (hK : AbstractAtlasScalarFlag B)
    (τTime : ℝ) (hτPos : 0<τTime)
    (hτAll : ∀ z : AbstractManifoldUnitState B,AbstractAtlasFirstConjugateAt B (fun r=>G.flow r z) τTime)
    (hp : IsCoveringMap p) (x : E) :
    letI := abstractScalarIsometryTopologicalGroup B G hn hK τTime hτPos hτAll
    ∀ D : Subgroup.connectedComponentOfOne N,∀ T : abstractActualCoverDeckSubgroup A p hLocal,
      D.val.val*T.val=T.val*D.val.val := by
  letI := abstractScalarIsometryCompact B G hn hK τTime hτPos hτAll
  letI := abstractScalarIsometryHausdorff B hn
  letI := abstractScalarIsometryTopologicalGroup B G hn hK τTime hτPos hτAll
  let S := Subgroup.connectedComponentOfOne N
  letI : ConnectedSpace S := actualConnectedGroup_connected
  let Dk := abstractActualCoverDeckSubgroup A p hLocal
  intro g t
  let f : S→K := fun a=>a.val.val*t.val*a.val.val⁻¹
  have hf : Continuous f := by unfold f;fun_prop
  have hF : ∀ a,f a∈Dk := fun a=>abstractActualProjectableConjugatesDeck A p hLocal a.val t
  let C : Set S := {a | f a=t.val}
  have hC : IsClosed C := isClosed_eq hf continuous_const
  have hFinite := abstractActualCoverDeckSubgroupFinite A p hLocal hp x
  have hCo : IsOpen C := by
    have he : Cᶜ=f ⁻¹' ((Dk:Set K)\{t.val}) := by
      ext a; simp [C,hF a]
    have hclosed : IsClosed ((Dk:Set K)\{t.val}) := hFinite.diff.isClosed
    exact isClosed_compl_iff.mp (he ▸ hclosed.preimage hf)
  have h1 : (1:S)∈C := by change f 1=t.val;simp [f]
  have hAll : C=univ := IsClopen.eq_univ ⟨hC,hCo⟩ ⟨1,h1⟩
  have hg : f g=t.val := by
    have h : g∈C := hAll.symm ▸ Set.mem_univ g
    exact h
  exact (mul_inv_eq_iff_eq_mul).mp hg

end
end HomogeneousRanders
