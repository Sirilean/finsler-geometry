import HomogeneousRanders.AbstractActualIsometryJointEvaluation
import HomogeneousRanders.ActualSphereActionActualMatrixEmbedding

/-! The genuine compact isometry group is second countable.
The actual topological sphere conclusion makes the underlying
manifold second countable; evaluation on a countable dense
subset separates continuous isometries. The compact-to-
Hausdorff embedding then supplies second countability in the
same pointwise topology. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [SimplyConnectedSpace M] [CompactSpace M]
  {I : Type v} (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
  (hn : 2≤n) (hK : AbstractAtlasConstantFlag A 1)
local instance : TopologicalSpace (AbstractActualIsometryGroup A) := abstractActualIsometryTopology A
local notation "K" => AbstractActualIsometryGroup A

set_option linter.unusedSectionVars false in
include A G hn hK in
theorem abstractActualConstantFlagSecondCountable : SecondCountableTopology M := by
  let x := Classical.choice (inferInstance : Nonempty M)
  obtain ⟨i,hi⟩ := A.cover x
  let q : (A.chart i).target := ⟨A.chart i x,(A.chart i).map_source hi⟩
  let u := Classical.choice (abstractGaugeUnitNonempty (by omega : 1≤n) (abstractAtlasGauge A i q))
  obtain ⟨e⟩ := abstractActualCompleteConstantFlagSphere A G i q u hn hK
  letI : SecondCountableTopology (Vec (Fin (n+1))) :=
    inferInstanceAs (SecondCountableTopology (Fin (n+1)→ℝ))
  letI : SecondCountableTopology (RoundSphereType n) :=
    (show IsEmbedding (Subtype.val : RoundSphereType n→Vec (Fin (n+1))) from
      IsEmbedding.subtypeVal).secondCountableTopology
  exact e.symm.isEmbedding.secondCountableTopology

include G hn hK in
theorem abstractActualIsometrySecondCountable : SecondCountableTopology K := by
  letI := abstractActualConstantFlagSecondCountable A G hn hK
  letI := abstractActualIsometryCompact A G hn hK
  letI := abstractActualIsometryHausdorff A hn
  obtain ⟨S,hS,hDense⟩ := TopologicalSpace.exists_countable_dense M
  letI : Countable S := hS.to_subtype
  let f := fun D : K=>fun x : S=>D.val x.val
  have hf : Continuous f := continuous_pi (fun x=>abstractActualIsometryBaseEvaluationContinuous A hn x.val)
  have hInj : Injective f := by
    intro D E h
    apply Subtype.ext
    ext x
    have hClosed : IsClosed {y : M | D.val y=E.val y} := isClosed_eq D.val.continuous E.val.continuous
    have hsub : S⊆{y : M | D.val y=E.val y} := fun y hy=>congrFun h ⟨y,hy⟩
    exact closure_minimal hsub hClosed (hDense x)
  exact ((hf.isClosedEmbedding hInj).isEmbedding).secondCountableTopology

end
end HomogeneousRanders
