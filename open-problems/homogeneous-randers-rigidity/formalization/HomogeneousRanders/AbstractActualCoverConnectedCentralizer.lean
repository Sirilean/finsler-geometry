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
local instance : TopologicalSpace K := abstractActualIsometryTopology B
local notation "N" => abstractCoverProjectableIsometryGroup A p hLocal

def abstractActualCoverDeckSubgroup : Subgroup K where
  carrier := {D | ∀ x,p (D.val x)=p x}
  one_mem' := fun _=>rfl
  mul_mem' := fun hD hE x=>(hD _).trans (hE x)
  inv_mem' := by
    intro D hD
    change ∀ x,p (D.val x)=p x at hD
    change ∀ x,p (D.val.symm x)=p x
    intro x
    have h:=hD (D.val.symm x)
    rw [D.val.apply_symm_apply] at h
    exact h.symm

theorem abstractActualCoverDeckSubgroupFinite (hp : IsCoveringMap p) (x : E) :
    (abstractActualCoverDeckSubgroup A p hLocal : Set K).Finite := by
  have hf := abstractCompactCoverDeckFinite hp x
  let f : abstractActualCoverDeckSubgroup A p hLocal→ActualDeck p :=
    fun D=>⟨D.val.val,by
      have h:=D.property
      change ∀ x,p (D.val.val x)=p x at h
      exact h⟩
  have hinj : Injective f := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun d : ActualDeck p => d.val) h
  letI : Finite (ActualDeck p) := hf.to_subtype
  letI : Finite (abstractActualCoverDeckSubgroup A p hLocal) := Finite.of_injective f hinj
  exact Set.toFinite _

theorem abstractActualProjectableConjugatesDeck
    (D : N) (T : abstractActualCoverDeckSubgroup A p hLocal) :
    D.val*T.val*D.val⁻¹∈abstractActualCoverDeckSubgroup A p hLocal := by
  have _originalSimplyConnected : SimplyConnectedSpace E := inferInstance
  have _originalCompact : CompactSpace E := inferInstance
  change ∀ x,p (D.val.val (T.val.val (D.val.val.symm x)))=p x
  intro x
  have hT : ∀ y,p (T.val.val y)=p y := T.property
  have hD : ∀ a b,p a=p b→p (D.val.val a)=p (D.val.val b) := D.property.1
  have h := hD _ _ (hT (D.val.val.symm x))
  rw [D.val.val.apply_symm_apply] at h
  exact h

theorem abstractActualConnectedProjectableTransitive
    (G : AbstractActualCompleteFlow (AbstractAtlasGeo B)) (hn : 2≤n) (hK : AbstractAtlasConstantFlag B 1)
    (hp : IsCoveringMap p) (hE : ActualLocalPathBasis E) (hH : AbstractAtlasHomogeneous A) :
    letI := abstractActualIsometryTopologicalGroup B G hn hK
    ∀ x y : E,∃ D : Subgroup.connectedComponentOfOne N,D.val.val.val x=y := by
  letI := abstractActualIsometryCompact B G hn hK
  letI := abstractActualIsometryHausdorff B hn
  letI := abstractActualIsometryTopologicalGroup B G hn hK
  letI : CompactSpace N := isCompact_iff_compactSpace.mp
    (abstractCoverProjectableGroupClosed A p hLocal G hn hK hp).isCompact
  letI := abstractCoverProjectableGroupContinuousAction A p hLocal G hn hK
  have hLie : Nonempty (ActualLieRecognition.{w,0} N) :=
    abstractCoverProjectableGroupLie A p hLocal G hn hK hp
  obtain ⟨L⟩ := hLie
  letI : NormedAddCommGroup L.E := L.normE
  letI : NormedSpace ℝ L.E := L.realE
  letI : ChartedSpace L.E N := L.charted
  letI : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace L.E N
  exact actualIdentityComponentSubgroupTransitive (abstractCoverProjectableGroupTransitive A p hLocal hp hE hH)

theorem abstractActualConnectedProjectableCentralizesDeck
    (G : AbstractActualCompleteFlow (AbstractAtlasGeo B)) (hn : 2≤n) (hK : AbstractAtlasConstantFlag B 1)
    (hp : IsCoveringMap p) (x : E) :
    letI := abstractActualIsometryTopologicalGroup B G hn hK
    ∀ D : Subgroup.connectedComponentOfOne N,∀ T : abstractActualCoverDeckSubgroup A p hLocal,
      D.val.val*T.val=T.val*D.val.val := by
  letI := abstractActualIsometryCompact B G hn hK
  letI := abstractActualIsometryHausdorff B hn
  letI := abstractActualIsometryTopologicalGroup B G hn hK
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
