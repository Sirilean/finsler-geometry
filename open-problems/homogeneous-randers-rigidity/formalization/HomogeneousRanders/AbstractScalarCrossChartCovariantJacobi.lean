import HomogeneousRanders.AbstractScalarCrossChartConnection
import HomogeneousRanders.AbstractNormalJacobiGram

/-! Carry actual covariant derivatives of true abstract normal
Jacobi fields through genuine overlap coordinates. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)

theorem abstractSprayVerticalMatrixAction (i : I) (q v w : Vec (Fin n))
    (hq : q∈(A.chart i).target) (hv : v≠0) :
    matrixAct (sprayVerticalMatrix (abstractAtlasEnergy A i) q v) w=
      fderiv ℝ (spray (abstractAtlasEnergy A i) q) v w := by
  have _baseHausdorff : T2Space M := inferInstance
  let L := abstractAtlasEnergy A i
  have hs := abstractAtlasSpraySmooth A i q v hq hv
  have hmap : DifferentiableAt ℝ (fun r : Vec (Fin n) => (q,r)) v := by fun_prop
  have h := (hs.differentiableAt (by simp)).comp v hmap
  funext j
  have hp := (ContinuousLinearMap.proj j).hasFDerivAt.comp v h.hasFDerivAt
  have he := congrArg (fun D : Vec (Fin n) →L[ℝ] ℝ => D w) hp.fderiv
  change fderiv ℝ (sprayComp L j q) v w=(fderiv ℝ (spray L q) v w) j at he
  rw [←he,derivativeCoordinateExpansion]
  unfold matrixAct sprayVerticalMatrix dY
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem abstractCoordinateCovariantEq (i : I) (q v j : ℝ→Vec (Fin n)) (t : ℝ)
    (hq : q t∈(A.chart i).target) (hv : v t≠0) :
    coordinateCovariantAt (abstractAtlasEnergy A i) q v j t=
      covariantFieldValue (fun r=>sprayVerticalMatrix (abstractAtlasEnergy A i) (q r) (v r)) j t := by
  unfold coordinateCovariantAt covariantFieldValue
  rw [abstractSprayVerticalMatrixAction A i (q t) (v t) (j t) hq hv]

theorem abstractCoordinateJacobiCovariantRate
    (γ : ℝ→AbstractManifoldUnitState A) (J : ℝ→AbstractManifoldTangent A)
    (hγ : AbstractAtlasGlobalUnitGeodesic A γ) (hJ : AbstractAtlasNormalJacobi A γ J)
    (i : I) (t : ℝ) (hi : abstractUnitStateBase A (γ t)∈(A.chart i).source) :
    let q := fun r=>abstractStatePosition A i (γ r)
    let v := fun r=>abstractStateVelocity A i (γ r)
    let j := fun r=>abstractTangentCoordinateVelocity A i (J r)
    let L := abstractAtlasEnergy A i
    let D := fun r=>coordinateCovariantAt L q v j r
    HasDerivAt D (-fderiv ℝ (spray L (q t)) (v t) (D t)-
      matrixAct (curvatureMatrix L (q t) (v t)) (j t)) t := by
  let q := fun r=>abstractStatePosition A i (γ r)
  let v := fun r=>abstractStateVelocity A i (γ r)
  let j := fun r=>abstractTangentCoordinateVelocity A i (J r)
  let L := abstractAtlasEnergy A i
  let N := fun r=>sprayVerticalMatrix L (q r) (v r)
  let D := fun r=>coordinateCovariantAt L q v j r
  let D' := covariantFieldValue N j
  obtain ⟨hq,hv⟩ := (hγ t).2 i hi
  obtain ⟨hjs,hjn,hjlin⟩ := hJ.2 i t hi
  obtain ⟨hqt,hvt⟩ := abstractUnitStateSlit A i (γ t) hi
  have hj : HasDerivAt j (deriv j t) t := (hjs.differentiableAt (by simp)).hasDerivAt
  have hjd : HasDerivAt (deriv j) (deriv (deriv j) t) t :=
    (show ContDiffAt ℝ ∞ (deriv j) t from (hjs.fderiv_right (m:=∞) (by simp)).clm_apply (contDiffAt_const (c:=(1:ℝ)))).differentiableAt (by simp) |>.hasDerivAt
  have hd := abstractAtlasJacobiCovariantDerivative A i q v j (deriv j) t hqt hvt hq hv hj
    (by rwa [hjlin] at hjd)
  have hnear : ∀ᶠ r in nhds t,abstractUnitStateBase A (γ r)∈(A.chart i).source :=
    ((abstractUnitStateBaseContinuous A).continuousAt.comp (hγ t).1).eventually
      ((A.chart i).open_source.mem_nhds hi)
  have he : D'=ᶠ[nhds t] D := by
    filter_upwards [hnear] with r hr
    obtain ⟨hqr,hvr⟩ := abstractUnitStateSlit A i (γ r) hr
    exact (abstractCoordinateCovariantEq A i q v j r hqr hvr).symm
  change HasDerivAt D' (-matrixAct (N t) (D' t)-matrixAct (curvatureMatrix L (q t) (v t)) (j t)) t at hd
  have h := hd.congr_of_eventuallyEq he.symm
  change HasDerivAt D (-matrixAct (sprayVerticalMatrix (abstractAtlasEnergy A i) (q t) (v t)) (D' t)-matrixAct (curvatureMatrix L (q t) (v t)) (j t)) t at h
  rw [he.eq_of_nhds,abstractSprayVerticalMatrixAction A i (q t) (v t) (D t) hqt hvt] at h
  exact h

theorem abstractCoordinateJacobiSecondCovariant
    (γ : ℝ→AbstractManifoldUnitState A) (J : ℝ→AbstractManifoldTangent A)
    (hγ : AbstractAtlasGlobalUnitGeodesic A γ) (hJ : AbstractAtlasNormalJacobi A γ J)
    (i : I) (t : ℝ) (hi : abstractUnitStateBase A (γ t)∈(A.chart i).source) :
    let q := fun r=>abstractStatePosition A i (γ r)
    let v := fun r=>abstractStateVelocity A i (γ r)
    let j := fun r=>abstractTangentCoordinateVelocity A i (J r)
    let L := abstractAtlasEnergy A i
    let D := fun r=>coordinateCovariantAt L q v j r
    coordinateCovariantAt L q v D t= -matrixAct (curvatureMatrix L (q t) (v t)) (j t) := by
  dsimp only
  rw [coordinateCovariantAt]
  rw [(abstractCoordinateJacobiCovariantRate A γ J hγ hJ i t hi).deriv]
  abel

end
end HomogeneousRanders
