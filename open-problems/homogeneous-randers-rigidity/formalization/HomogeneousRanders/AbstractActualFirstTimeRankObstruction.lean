import HomogeneousRanders.AbstractActualParametricConjugateEndpoint
import HomogeneousRanders.RankOneEndpointNoWedge

/-! The rank-one endpoint obstruction applies directly to an actual
abstract-manifold two-parameter family of independent angular initial
directions. This does not invoke any topological rank theorem beyond
the explicit ordinary inverse-function calculation. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))

theorem abstractActualFirstTimeRankObstruction
    (hn : 2≤n) (hK : AbstractAtlasScalarFlag A)
    (c : ℝ×ℝ→AbstractManifoldUnitState A) (T : ℝ×ℝ→ℝ)
    (i j : I) (p : ℝ×ℝ)
    (hT : ContDiffAt ℝ 1 T p)
    (hData : ∀ᶠ q in nhds p,
      ContinuousAt c q ∧ abstractUnitStateBase A (c q)∈(A.chart i).source ∧
      ContDiffAt ℝ 1 (abstractStatePhaseCoordinates A i∘c) q ∧
      (∀ᶠ x in nhds q,abstractUnitStateBase A (c x)=abstractUnitStateBase A (c q)) ∧
      ContDiffAt ℝ 1 T q ∧
      AbstractAtlasConjugateAt A (fun r=>G.flow r (c q)) (T q) ∧
      abstractUnitStateBase A (G.flow (T q) (c q))∈(A.chart j).source)
    (hAngular : Function.Injective (fderiv ℝ (abstractStateVelocity A i∘c) p)) :
    fderiv ℝ T p (1,0)=0 := by
  let Y := fun x=>abstractStatePosition A j (G.flow (T x) (c x))
  let U := fun x=>abstractStateVelocity A j (G.flow (T x) (c x))
  have hEndpoint : ∀ᶠ q in nhds p,
      HasFDerivAt Y (fderiv ℝ Y q) q ∧ DifferentiableAt ℝ U q ∧
      (∀ v : ℝ×ℝ,fderiv ℝ Y q v=fderiv ℝ T q v • U q) ∧
      ∀ v : ℝ×ℝ,fderiv ℝ T q v=0→fderiv ℝ U q v=0→
        fderiv ℝ (abstractStateVelocity A i∘c) q v=0 := by
    filter_upwards [hData] with q hq
    obtain ⟨hc,hi,hci,hbase,hTq,hConj,hj⟩ := hq
    exact abstractActualParametricConjugateEndpoint A G hn hK c q hc i hi hci hbase T hTq hConj j hj
  have hU := hEndpoint.self_of_nhds.2.1
  by_contra hfirst
  have hY : ∀ᶠ q in nhds p,HasFDerivAt Y (fderiv ℝ Y q) q ∧
      ∀ v : ℝ×ℝ,fderiv ℝ Y q v=fderiv ℝ T q v • U q := by
    filter_upwards [hEndpoint] with q hq
    exact ⟨hq.1,hq.2.2.1⟩
  obtain ⟨v,hv,hTv,hUv⟩ := rankOneEndpointKernelVelocity T Y U p hT hU hfirst hY
  have hzero := hEndpoint.self_of_nhds.2.2.2 v hTv hUv
  have hv0 : v=0 := hAngular (hzero.trans (map_zero _).symm)
  rw [hv0] at hv
  norm_num at hv

end
end HomogeneousRanders
