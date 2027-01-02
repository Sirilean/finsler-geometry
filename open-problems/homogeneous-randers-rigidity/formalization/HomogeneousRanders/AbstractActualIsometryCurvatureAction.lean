import HomogeneousRanders.AbstractActualIsometryJacobiVariation
import HomogeneousRanders.AbstractScalarIsometryConnection

/-! Actual isometry curvature covariance on true normal initial
variations, obtained by iterating the derived covariant connection
law with the genuine transformed Jacobi field. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
  (ψ : AbstractAtlasIsometry A)
  (c : ℝ→AbstractManifoldUnitState A)

theorem abstractActualIsometryJacobiCoordinates
    (hc : AbstractSmoothInitialFamily A c) (i j : I) (t : ℝ)
    (hi : abstractUnitStateBase A (G.flow t (c 0))∈(A.chart i).source)
    (hj : ψ.base (abstractUnitStateBase A (G.flow t (c 0)))∈(A.chart j).source) :
    let z := G.flow t (c 0)
    let y := G.flow t (abstractAtlasUnitLift A ψ (c 0))
    let a := abstractIsometryCoordinateMap A ψ.base i j
    let q := abstractStatePosition A i z
    let v := abstractStateVelocity A i z
    a q=abstractStatePosition A j y ∧
      fderiv ℝ a q v=abstractStateVelocity A j y ∧
      fderiv ℝ a q (abstractTangentCoordinateVelocity A i (abstractActualInitialJacobi A G c t))=
        abstractTangentCoordinateVelocity A j (abstractActualInitialJacobi A G (abstractAtlasUnitLift A ψ∘c) t) := by
  let z := G.flow t (c 0)
  let y := G.flow t (abstractAtlasUnitLift A ψ (c 0))
  have hy : y=abstractAtlasUnitLift A ψ z := (abstractActualIsometryFlowEquivariant A G ψ (c 0) t).symm
  have h := abstractAtlasIsometryPhaseCoordinates A ψ z i j hi hj
  rw [←hy] at h
  exact ⟨(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm,
    (abstractActualIsometryJacobiVariationCoordinate A G ψ c hc i j t hi hj).symm⟩

theorem abstractActualIsometryJacobiCovariantRegistration
    (hc : AbstractSmoothInitialFamily A c)
    (hJ : AbstractAtlasNormalJacobi A (fun r=>G.flow r (c 0)) (abstractActualInitialJacobi A G c))
    (i k : I) (t : ℝ)
    (hi : abstractUnitStateBase A (G.flow t (c 0))∈(A.chart i).source)
    (hk : ψ.base (abstractUnitStateBase A (G.flow t (c 0)))∈(A.chart k).source) :
    let z := fun r=>G.flow r (c 0)
    let y := fun r=>G.flow r (abstractAtlasUnitLift A ψ (c 0))
    let q := fun r=>abstractStatePosition A i (z r)
    let v := fun r=>abstractStateVelocity A i (z r)
    let j := fun r=>abstractTangentCoordinateVelocity A i (abstractActualInitialJacobi A G c r)
    let Q := fun r=>abstractStatePosition A k (y r)
    let V := fun r=>abstractStateVelocity A k (y r)
    let K := fun r=>abstractTangentCoordinateVelocity A k (abstractActualInitialJacobi A G (abstractAtlasUnitLift A ψ∘c) r)
    coordinateCovariantAt (abstractAtlasEnergy A k) Q V K t=
      fderiv ℝ (abstractIsometryCoordinateMap A ψ.base i k) (q t)
        (coordinateCovariantAt (abstractAtlasEnergy A i) q v j t) := by
  let z := fun r=>G.flow r (c 0)
  let y := fun r=>G.flow r (abstractAtlasUnitLift A ψ (c 0))
  let q := fun r=>abstractStatePosition A i (z r)
  let v := fun r=>abstractStateVelocity A i (z r)
  let j := fun r=>abstractTangentCoordinateVelocity A i (abstractActualInitialJacobi A G c r)
  let Q := fun r=>abstractStatePosition A k (y r)
  let V := fun r=>abstractStateVelocity A k (y r)
  let K := fun r=>abstractTangentCoordinateVelocity A k (abstractActualInitialJacobi A G (abstractAtlasUnitLift A ψ∘c) r)
  let a := abstractIsometryCoordinateMap A ψ.base i k
  obtain ⟨hqt,hvt⟩ := abstractUnitStateSlit A i (z t) hi
  have hqk : ψ.base ((A.chart i).symm (q t))∈(A.chart k).source := by
    change ψ.base ((A.chart i).symm (A.chart i (abstractUnitStateBase A (z t))))∈_
    rw [(A.chart i).left_inv hi];exact hk
  have hγ := abstractAtlasCompleteFlowGlobalGeodesic A G (c 0)
  have hq := ((hγ t).2 i hi).1
  have hjs := (hJ.2 i t hi).1
  have h := abstractIsometryCovariantAt A ψ i k q v j t hqt hvt hqk hq (hjs.differentiableAt (by simp))
  have hnear : ∀ᶠ r in nhds t,abstractUnitStateBase A (z r)∈(A.chart i).source ∧
      ψ.base (abstractUnitStateBase A (z r))∈(A.chart k).source := by
    have hc' := (abstractUnitStateBaseContinuous A).continuousAt.comp (hγ t).1
    filter_upwards [hc'.eventually ((A.chart i).open_source.mem_nhds hi),
      (ψ.base.continuous.continuousAt.comp hc').eventually ((A.chart k).open_source.mem_nhds hk)] with r hr hs
    exact ⟨hr,hs⟩
  obtain ⟨hQ,hV,hK0⟩ := abstractActualIsometryJacobiCoordinates A G ψ c hc i k t hi hk
  have hK : (fun r=>fderiv ℝ a (q r) (j r))=ᶠ[nhds t] K := by
    filter_upwards [hnear] with r hr
    exact (abstractActualIsometryJacobiCoordinates A G ψ c hc i k r hr.1 hr.2).2.2
  change coordinateCovariantAt (abstractAtlasEnergy A k)
      (fun r=>a (q r)) (fun r=>fderiv ℝ a (q r) (v r))
      (fun r=>fderiv ℝ a (q r) (j r)) t =
    fderiv ℝ a (q t) (coordinateCovariantAt (abstractAtlasEnergy A i) q v j t) at h
  change coordinateCovariantAt (abstractAtlasEnergy A k) Q V K t =
    fderiv ℝ a (q t) (coordinateCovariantAt (abstractAtlasEnergy A i) q v j t)
  exact (covariantAtCongrEventually _ _ _ _ _ _ _ t hQ hV hK).symm.trans h

theorem abstractActualIsometryJacobiSecondCovariantRegistration
    (hc : AbstractSmoothInitialFamily A c)
    (hJ : AbstractAtlasNormalJacobi A (fun r=>G.flow r (c 0)) (abstractActualInitialJacobi A G c))
    (i k : I) (t : ℝ)
    (hi : abstractUnitStateBase A (G.flow t (c 0))∈(A.chart i).source)
    (hk : ψ.base (abstractUnitStateBase A (G.flow t (c 0)))∈(A.chart k).source) :
    let z := fun r=>G.flow r (c 0)
    let y := fun r=>G.flow r (abstractAtlasUnitLift A ψ (c 0))
    let q := fun r=>abstractStatePosition A i (z r)
    let v := fun r=>abstractStateVelocity A i (z r)
    let j := fun r=>abstractTangentCoordinateVelocity A i (abstractActualInitialJacobi A G c r)
    let Q := fun r=>abstractStatePosition A k (y r)
    let V := fun r=>abstractStateVelocity A k (y r)
    let K := fun r=>abstractTangentCoordinateVelocity A k (abstractActualInitialJacobi A G (abstractAtlasUnitLift A ψ∘c) r)
    let jD := fun r=>coordinateCovariantAt (abstractAtlasEnergy A i) q v j r
    let kD := fun r=>coordinateCovariantAt (abstractAtlasEnergy A k) Q V K r
    coordinateCovariantAt (abstractAtlasEnergy A k) Q V kD t=
      fderiv ℝ (abstractIsometryCoordinateMap A ψ.base i k) (q t)
        (coordinateCovariantAt (abstractAtlasEnergy A i) q v jD t) := by
  let z := fun r=>G.flow r (c 0)
  let y := fun r=>G.flow r (abstractAtlasUnitLift A ψ (c 0))
  let q := fun r=>abstractStatePosition A i (z r)
  let v := fun r=>abstractStateVelocity A i (z r)
  let j := fun r=>abstractTangentCoordinateVelocity A i (abstractActualInitialJacobi A G c r)
  let Q := fun r=>abstractStatePosition A k (y r)
  let V := fun r=>abstractStateVelocity A k (y r)
  let K := fun r=>abstractTangentCoordinateVelocity A k (abstractActualInitialJacobi A G (abstractAtlasUnitLift A ψ∘c) r)
  let jD := fun r=>coordinateCovariantAt (abstractAtlasEnergy A i) q v j r
  let kD := fun r=>coordinateCovariantAt (abstractAtlasEnergy A k) Q V K r
  let a := abstractIsometryCoordinateMap A ψ.base i k
  obtain ⟨hqt,hvt⟩ := abstractUnitStateSlit A i (z t) hi
  have hqk : ψ.base ((A.chart i).symm (q t))∈(A.chart k).source := by
    change ψ.base ((A.chart i).symm (A.chart i (abstractUnitStateBase A (z t))))∈_
    rw [(A.chart i).left_inv hi];exact hk
  have hγ := abstractAtlasCompleteFlowGlobalGeodesic A G (c 0)
  have hq := ((hγ t).2 i hi).1
  have hjD := (abstractCoordinateJacobiCovariantRate A z (abstractActualInitialJacobi A G c) hγ hJ i t hi).differentiableAt
  have h := abstractIsometryCovariantAt A ψ i k q v jD t hqt hvt hqk hq hjD
  have hnear : ∀ᶠ r in nhds t,abstractUnitStateBase A (z r)∈(A.chart i).source ∧
      ψ.base (abstractUnitStateBase A (z r))∈(A.chart k).source := by
    have hc' := (abstractUnitStateBaseContinuous A).continuousAt.comp (hγ t).1
    filter_upwards [hc'.eventually ((A.chart i).open_source.mem_nhds hi),
      (ψ.base.continuous.continuousAt.comp hc').eventually ((A.chart k).open_source.mem_nhds hk)] with r hr hs
    exact ⟨hr,hs⟩
  obtain ⟨hQ,hV,hK0⟩ := abstractActualIsometryJacobiCoordinates A G ψ c hc i k t hi hk
  have hK : (fun r=>fderiv ℝ a (q r) (jD r))=ᶠ[nhds t] kD := by
    filter_upwards [hnear] with r hr
    exact (abstractActualIsometryJacobiCovariantRegistration A G ψ c hc hJ i k r hr.1 hr.2).symm
  change coordinateCovariantAt (abstractAtlasEnergy A k)
      (fun r=>a (q r)) (fun r=>fderiv ℝ a (q r) (v r))
      (fun r=>fderiv ℝ a (q r) (jD r)) t =
    fderiv ℝ a (q t) (coordinateCovariantAt (abstractAtlasEnergy A i) q v jD t) at h
  change coordinateCovariantAt (abstractAtlasEnergy A k) Q V kD t =
    fderiv ℝ a (q t) (coordinateCovariantAt (abstractAtlasEnergy A i) q v jD t)
  exact (covariantAtCongrEventually _ _ _ _ _ _ _ t hQ hV hK).symm.trans h

theorem abstractActualIsometryJacobiCurvatureAction
    (hc : AbstractSmoothInitialFamily A c)
    (hJ : AbstractAtlasNormalJacobi A (fun r=>G.flow r (c 0)) (abstractActualInitialJacobi A G c))
    (i k : I) (t : ℝ)
    (hi : abstractUnitStateBase A (G.flow t (c 0))∈(A.chart i).source)
    (hk : ψ.base (abstractUnitStateBase A (G.flow t (c 0)))∈(A.chart k).source) :
    let z := G.flow t (c 0)
    let y := G.flow t (abstractAtlasUnitLift A ψ (c 0))
    let q := abstractStatePosition A i z
    let v := abstractStateVelocity A i z
    let j := abstractTangentCoordinateVelocity A i (abstractActualInitialJacobi A G c t)
    let Q := abstractStatePosition A k y
    let V := abstractStateVelocity A k y
    let K := abstractTangentCoordinateVelocity A k (abstractActualInitialJacobi A G (abstractAtlasUnitLift A ψ∘c) t)
    matrixAct (curvatureMatrix (abstractAtlasEnergy A k) Q V) K=
      fderiv ℝ (abstractIsometryCoordinateMap A ψ.base i k) q
        (matrixAct (curvatureMatrix (abstractAtlasEnergy A i) q v) j) := by
  let z := fun r=>G.flow r (c 0)
  let y := fun r=>G.flow r (abstractAtlasUnitLift A ψ (c 0))
  let J := abstractActualInitialJacobi A G c
  let K := abstractActualInitialJacobi A G (abstractAtlasUnitLift A ψ∘c)
  have hγ := abstractAtlasCompleteFlowGlobalGeodesic A G (c 0)
  have hδ := abstractAtlasCompleteFlowGlobalGeodesic A G (abstractAtlasUnitLift A ψ (c 0))
  have hK := abstractActualIsometryNormalJacobiVariation A G ψ c hc hJ
  have hk' : abstractUnitStateBase A (y t)∈(A.chart k).source := by
    change abstractUnitStateBase A (G.flow t (abstractAtlasUnitLift A ψ (c 0)))∈_
    rwa [←abstractActualIsometryFlowEquivariant A G ψ (c 0) t,abstractAtlasUnitLiftBase]
  have h := abstractActualIsometryJacobiSecondCovariantRegistration A G ψ c hc hJ i k t hi hk
  dsimp only at h
  have htarget := abstractCoordinateJacobiSecondCovariant A y K hδ hK k t hk'
  have hsource := abstractCoordinateJacobiSecondCovariant A z J hγ hJ i t hi
  dsimp only at htarget hsource
  rw [htarget,hsource,map_neg] at h
  exact neg_injective h

end
end HomogeneousRanders
