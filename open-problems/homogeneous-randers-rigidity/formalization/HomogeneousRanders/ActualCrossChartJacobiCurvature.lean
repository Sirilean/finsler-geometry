import HomogeneousRanders.ActualCrossChartCovariant
import HomogeneousRanders.ActualLocalScalarCurvature

/-! The actual curvature acting on a true normal Jacobi field
is chart independent: iterate the genuine covariant-change
formula, then use the actual Jacobi equation. This is
sufficient to register one global scalar curvature function
along a geodesic with a nonzero true normal field. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

theorem actualSprayVerticalMatrixAction {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v w : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) :
    matrixAct (sprayVerticalMatrix (chartEnergy F C) q v) w=
      fderiv ℝ (spray (chartEnergy F C) q) v w := by
  let L := chartEnergy F C
  have hs := actualCanonicalSpraySmooth F C q v hq hv
  have hmap : DifferentiableAt ℝ (fun r : Vec (Fin n) => (q,r)) v := by fun_prop
  have h := (hs.differentiableAt (by simp)).comp v hmap
  funext i
  have hp := (ContinuousLinearMap.proj i).hasFDerivAt.comp v h.hasFDerivAt
  have he := congrArg (fun A : Vec (Fin n) →L[ℝ] ℝ => A w) hp.fderiv
  change fderiv ℝ (sprayComp L i q) v w=(fderiv ℝ (spray L q) v w) i at he
  rw [←he,derivativeCoordinateExpansion]
  unfold matrixAct sprayVerticalMatrix dY
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem actualCoordinateCovariantEq {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v j : ℝ → Vec (Fin n)) (t : ℝ)
    (hq : q t∈C.U) (hv : v t≠0) :
    coordinateCovariantAt (chartEnergy F C) q v j t=
      covariantFieldValue (fun r => sprayVerticalMatrix (chartEnergy F C) (q r) (v r)) j t := by
  unfold coordinateCovariantAt covariantFieldValue
  rw [actualSprayVerticalMatrixAction F C (q t) (v t) (j t) hq hv]

theorem actualCoordinateCovariantJacobiRate {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (γ J : ℝ → Vec ι) (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J)
    (t : ℝ) (ht : γ t∈C.X '' C.U) :
    let q := fun r => C.Y (γ r)
    let v := deriv q
    let j := fun r => fderiv ℝ C.Y (γ r) (J r)
    let L := chartEnergy F C
    let D := fun r => coordinateCovariantAt L q v j r
    HasDerivAt D (-fderiv ℝ (spray L (q t)) (v t) (D t)-
      matrixAct (curvatureMatrix L (q t) (v t)) (j t)) t := by
  let q := fun r => C.Y (γ r)
  let v := deriv q
  let j := fun r => fderiv ℝ C.Y (γ r) (J r)
  let L := chartEnergy F C
  let N := fun r => sprayVerticalMatrix L (q r) (v r)
  let D := fun r => coordinateCovariantAt L q v j r
  let D' := covariantFieldValue N j
  have hd := actualCanonicalJacobiCovariantDerivative F C γ J hγ hJ t ht
  obtain ⟨U,hU,hCU⟩ := C.relativelyOpen
  have hUt : γ t∈U := by rw [hCU] at ht;exact ht.1
  have he : D'=ᶠ[nhds t] D := by
    filter_upwards [hγ.1.continuous.continuousAt.eventually (hU.mem_nhds hUt)] with r hr
    have hr' : γ r∈C.X '' C.U := by rw [hCU];exact ⟨hr,(hγ.2.1 r).1⟩
    obtain ⟨hqr,_,_,hvr⟩ := geodesicChartVelocity F C γ hγ r hr'
    exact (actualCoordinateCovariantEq F C q v j r hqr hvr).symm
  obtain ⟨hqt,_,_,hvt⟩ := geodesicChartVelocity F C γ hγ t ht
  change HasDerivAt D' (-matrixAct (N t) (D' t)-matrixAct (curvatureMatrix L (q t) (v t)) (j t)) t at hd
  have h := hd.congr_of_eventuallyEq he.symm
  unfold N L at h
  rw [he.eq_of_nhds,actualSprayVerticalMatrixAction F C (q t) (v t) (D t) hqt hvt] at h
  exact h

theorem actualCoordinateJacobiSecondCovariant {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (γ J : ℝ → Vec ι) (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J)
    (t : ℝ) (ht : γ t∈C.X '' C.U) :
    let q := fun r => C.Y (γ r)
    let v := deriv q
    let j := fun r => fderiv ℝ C.Y (γ r) (J r)
    let L := chartEnergy F C
    let D := fun r => coordinateCovariantAt L q v j r
    coordinateCovariantAt L q v D t= -matrixAct (curvatureMatrix L (q t) (v t)) (j t) := by
  dsimp only
  rw [coordinateCovariantAt]
  rw [(actualCoordinateCovariantJacobiRate F C γ J hγ hJ t ht).deriv]
  abel

end
end HomogeneousRanders
