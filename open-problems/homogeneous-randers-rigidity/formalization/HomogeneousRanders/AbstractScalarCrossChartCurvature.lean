import HomogeneousRanders.AbstractScalarCrossChartCovariantJacobi
import HomogeneousRanders.AbstractActualFlowC1ShortChart

/-! The actual second covariant Jacobi derivative and curvature
operator are intertwined by actual abstract-manifold chart changes. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)

theorem abstractCrossChartJacobiCovariantRegistration
    (γ : ℝ→AbstractManifoldUnitState A) (J : ℝ→AbstractManifoldTangent A)
    (hγ : AbstractAtlasGlobalUnitGeodesic A γ) (hJ : AbstractAtlasNormalJacobi A γ J)
    (i k : I) (t : ℝ) (hi : abstractUnitStateBase A (γ t)∈(A.chart i).source)
    (hk : abstractUnitStateBase A (γ t)∈(A.chart k).source) :
    let q := fun r=>abstractStatePosition A i (γ r)
    let v := fun r=>abstractStateVelocity A i (γ r)
    let j := fun r=>abstractTangentCoordinateVelocity A i (J r)
    let Q := fun r=>abstractStatePosition A k (γ r)
    let V := fun r=>abstractStateVelocity A k (γ r)
    let K := fun r=>abstractTangentCoordinateVelocity A k (J r)
    coordinateCovariantAt (abstractAtlasEnergy A k) Q V K t=
      fderiv ℝ (abstractChartTransition A i k) (q t)
        (coordinateCovariantAt (abstractAtlasEnergy A i) q v j t) := by
  let q := fun r=>abstractStatePosition A i (γ r)
  let v := fun r=>abstractStateVelocity A i (γ r)
  let j := fun r=>abstractTangentCoordinateVelocity A i (J r)
  let Q := fun r=>abstractStatePosition A k (γ r)
  let V := fun r=>abstractStateVelocity A k (γ r)
  let K := fun r=>abstractTangentCoordinateVelocity A k (J r)
  let a := abstractChartTransition A i k
  obtain ⟨hqt,hvt⟩ := abstractUnitStateSlit A i (γ t) hi
  have hqk : (A.chart i).symm (q t)∈(A.chart k).source := by
    change (A.chart i).symm (A.chart i (abstractUnitStateBase A (γ t)))∈_
    rw [(A.chart i).left_inv hi];exact hk
  have hq := ((hγ t).2 i hi).1
  have hjs := (hJ.2 i t hi).1
  have h := abstractCrossChartCovariantAt A i k q v j t hqt hvt hqk hq
    (hjs.differentiableAt (by simp))
  have hnear : ∀ᶠ r in nhds t,abstractUnitStateBase A (γ r)∈(A.chart i).source ∧
      abstractUnitStateBase A (γ r)∈(A.chart k).source := by
    have hc := (abstractUnitStateBaseContinuous A).continuousAt.comp (hγ t).1
    filter_upwards [hc.eventually ((A.chart i).open_source.mem_nhds hi),
      hc.eventually ((A.chart k).open_source.mem_nhds hk)] with r hr hs
    exact ⟨hr,hs⟩
  have hQ : a (q t)=Q t := (congrArg Prod.fst (abstractStatePhaseTransition A i k (γ t) hi hk)).symm
  have hV : fderiv ℝ a (q t) (v t)=V t := (congrArg Prod.snd (abstractStatePhaseTransition A i k (γ t) hi hk)).symm
  have hK : (fun r=>fderiv ℝ a (q r) (j r))=ᶠ[nhds t] K := by
    filter_upwards [hnear] with r hr
    have h' := abstractTangentCoordinateTransition A (J r) i k
      (by rw [hJ.1 r];exact hr.1) (by rw [hJ.1 r];exact hr.2)
    rw [hJ.1 r] at h'
    exact h'.symm
  exact (covariantAtCongrEventually _ _ _ _ _ _ _ t hQ hV hK).symm.trans h

theorem abstractCrossChartJacobiSecondCovariantRegistration
    (γ : ℝ→AbstractManifoldUnitState A) (J : ℝ→AbstractManifoldTangent A)
    (hγ : AbstractAtlasGlobalUnitGeodesic A γ) (hJ : AbstractAtlasNormalJacobi A γ J)
    (i k : I) (t : ℝ) (hi : abstractUnitStateBase A (γ t)∈(A.chart i).source)
    (hk : abstractUnitStateBase A (γ t)∈(A.chart k).source) :
    let q := fun r=>abstractStatePosition A i (γ r)
    let v := fun r=>abstractStateVelocity A i (γ r)
    let j := fun r=>abstractTangentCoordinateVelocity A i (J r)
    let Q := fun r=>abstractStatePosition A k (γ r)
    let V := fun r=>abstractStateVelocity A k (γ r)
    let K := fun r=>abstractTangentCoordinateVelocity A k (J r)
    let jD := fun r=>coordinateCovariantAt (abstractAtlasEnergy A i) q v j r
    let kD := fun r=>coordinateCovariantAt (abstractAtlasEnergy A k) Q V K r
    coordinateCovariantAt (abstractAtlasEnergy A k) Q V kD t=
      fderiv ℝ (abstractChartTransition A i k) (q t)
        (coordinateCovariantAt (abstractAtlasEnergy A i) q v jD t) := by
  let q := fun r=>abstractStatePosition A i (γ r)
  let v := fun r=>abstractStateVelocity A i (γ r)
  let j := fun r=>abstractTangentCoordinateVelocity A i (J r)
  let Q := fun r=>abstractStatePosition A k (γ r)
  let V := fun r=>abstractStateVelocity A k (γ r)
  let K := fun r=>abstractTangentCoordinateVelocity A k (J r)
  let jD := fun r=>coordinateCovariantAt (abstractAtlasEnergy A i) q v j r
  let kD := fun r=>coordinateCovariantAt (abstractAtlasEnergy A k) Q V K r
  let a := abstractChartTransition A i k
  obtain ⟨hqt,hvt⟩ := abstractUnitStateSlit A i (γ t) hi
  have hqk : (A.chart i).symm (q t)∈(A.chart k).source := by
    change (A.chart i).symm (A.chart i (abstractUnitStateBase A (γ t)))∈_
    rw [(A.chart i).left_inv hi];exact hk
  have hq := ((hγ t).2 i hi).1
  have hjD := (abstractCoordinateJacobiCovariantRate A γ J hγ hJ i t hi).differentiableAt
  have h := abstractCrossChartCovariantAt A i k q v jD t hqt hvt hqk hq hjD
  have hnear : ∀ᶠ r in nhds t,abstractUnitStateBase A (γ r)∈(A.chart i).source ∧
      abstractUnitStateBase A (γ r)∈(A.chart k).source := by
    have hc := (abstractUnitStateBaseContinuous A).continuousAt.comp (hγ t).1
    filter_upwards [hc.eventually ((A.chart i).open_source.mem_nhds hi),
      hc.eventually ((A.chart k).open_source.mem_nhds hk)] with r hr hs
    exact ⟨hr,hs⟩
  have hQ : a (q t)=Q t := (congrArg Prod.fst (abstractStatePhaseTransition A i k (γ t) hi hk)).symm
  have hV : fderiv ℝ a (q t) (v t)=V t := (congrArg Prod.snd (abstractStatePhaseTransition A i k (γ t) hi hk)).symm
  have hK : (fun r=>fderiv ℝ a (q r) (jD r))=ᶠ[nhds t] kD := by
    filter_upwards [hnear] with r hr
    exact (abstractCrossChartJacobiCovariantRegistration A γ J hγ hJ i k r hr.1 hr.2).symm
  exact (covariantAtCongrEventually _ _ _ _ _ _ _ t hQ hV hK).symm.trans h

theorem abstractCrossChartJacobiCurvatureAction
    (γ : ℝ→AbstractManifoldUnitState A) (J : ℝ→AbstractManifoldTangent A)
    (hγ : AbstractAtlasGlobalUnitGeodesic A γ) (hJ : AbstractAtlasNormalJacobi A γ J)
    (i k : I) (t : ℝ) (hi : abstractUnitStateBase A (γ t)∈(A.chart i).source)
    (hk : abstractUnitStateBase A (γ t)∈(A.chart k).source) :
    let q := abstractStatePosition A i (γ t)
    let v := abstractStateVelocity A i (γ t)
    let j := abstractTangentCoordinateVelocity A i (J t)
    let Q := abstractStatePosition A k (γ t)
    let V := abstractStateVelocity A k (γ t)
    let K := abstractTangentCoordinateVelocity A k (J t)
    matrixAct (curvatureMatrix (abstractAtlasEnergy A k) Q V) K=
      fderiv ℝ (abstractChartTransition A i k) q
        (matrixAct (curvatureMatrix (abstractAtlasEnergy A i) q v) j) := by
  have h := abstractCrossChartJacobiSecondCovariantRegistration A γ J hγ hJ i k t hi hk
  dsimp only at h
  rw [abstractCoordinateJacobiSecondCovariant A γ J hγ hJ k t hk,
    abstractCoordinateJacobiSecondCovariant A γ J hγ hJ i t hi,map_neg] at h
  exact neg_injective h

end
end HomogeneousRanders
