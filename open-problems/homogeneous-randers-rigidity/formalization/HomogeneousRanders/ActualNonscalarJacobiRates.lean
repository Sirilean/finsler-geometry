import HomogeneousRanders.ActualMixedSquashedSupport

/-! Local actual Jacobi norm rates without a scalar curvature
hypothesis. The actual canonical curvature operator is retained
as a matrix, and metric compatibility gives the three precise
first-order norm identities needed for the pointwise fourth jet. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

theorem actualChartJacobiNormRatesNonscalar {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (γ J : ℝ→Vec ι) (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J)
    (t : ℝ) (ht : γ t∈C.X '' C.U) :
    let q := fun r=>C.Y (γ r)
    let v := deriv q
    let j := fun r=>fderiv ℝ C.Y (γ r) (J r)
    let L := chartEnergy F C
    let G := fun r=>gMatrix L (q r) (v r)
    let R := fun r=>curvatureMatrix L (q r) (v r)
    let D := fun r=>coordinateCovariantAt L q v j r
    let M := fun r=>bilinear (G r) (j r) (j r)
    let B := fun r=>bilinear (G r) (D r) (j r)
    let E := fun r=>bilinear (G r) (D r) (D r)
    let P := fun r=>bilinear (G r) (matrixAct (R r) (j r)) (j r)
    let Q := fun r=>bilinear (G r) (matrixAct (R r) (j r)) (D r)
    HasDerivAt M (2*B t) t ∧ HasDerivAt B (E t-P t) t ∧ HasDerivAt E (-2*Q t) t := by
  let q := fun r=>C.Y (γ r)
  let v := deriv q
  let j := fun r=>fderiv ℝ C.Y (γ r) (J r)
  let L := chartEnergy F C
  let G := fun r=>gMatrix L (q r) (v r)
  let R := fun r=>curvatureMatrix L (q r) (v r)
  let N := fun r=>sprayVerticalMatrix L (q r) (v r)
  let D := fun r=>coordinateCovariantAt L q v j r
  obtain ⟨hqt,hqs,_,hvt⟩ := geodesicChartVelocity F C γ hγ t ht
  have hq : HasDerivAt q (v t) t := (hqs.differentiableAt (by simp)).hasDerivAt
  have hv : HasDerivAt v ((-2:ℝ) • spray L (q t) (v t)) t := by
    have hd : ContDiffAt ℝ ∞ v t := (hqs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
    have he : deriv v t = (-2:ℝ) • spray L (q t) (v t) := hγ.2.2 C t ht
    rw [←he]
    exact (hd.differentiableAt (by simp)).hasDerivAt
  have hG : ∀ i j,HasDerivAt (fun r=>G r i j)
      (((N t).transpose*G t+G t*N t) i j) t := by
    intro i l
    have h := chartMetricEntryAlongGeodesic L q v t i l hq hv
      (actualChartEnergyJointSmooth F C (q t) (v t) hqt hvt)
    rw [←actualCanonicalMetricAlongGeodesic F C q v t hqt hvt hq hv] at h
    exact h
  have hj := ((actualChartJacobiSmooth F C γ J hγ hJ t ht).differentiableAt (by simp)).hasDerivAt
  have hDj := actualCoordinateCovariantJacobiRate F C γ J hγ hJ t ht
  have hD : HasDerivAt D (-matrixAct (N t) (D t)-matrixAct (R t) (j t)) t := by
    rw [actualSprayVerticalMatrixAction F C (q t) (v t) (D t) hqt hvt]
    exact hDj
  have hDj0 : deriv j t+matrixAct (N t) (j t)=D t := by
    rw [actualSprayVerticalMatrixAction F C (q t) (v t) (j t) hqt hvt]
    rfl
  have hDcov : (-matrixAct (N t) (D t)-matrixAct (R t) (j t))+matrixAct (N t) (D t)=
      -matrixAct (R t) (j t) := by abel
  have hs := actualChartMetricSymmetric F C (q t) (v t) hqt hvt
  have hm := covariantMetricDerivative G (N t) j j t _ _ hG hj hj
  have hb := covariantMetricDerivative G (N t) D j t _ _ hG hD hj
  have he := covariantMetricDerivative G (N t) D D t _ _ hG hD hD
  rw [hDj0,bilinearSymmetric (G t) hs (j t) (D t)] at hm
  rw [hDcov,hDj0,←neg_one_smul ℝ (matrixAct (R t) (j t)),bilinearSmulFirst] at hb
  rw [hDcov,←neg_one_smul ℝ (matrixAct (R t) (j t)),
    bilinearSmulFirst,bilinearSmulSecondActual,bilinearSymmetric (G t) hs (D t) (matrixAct (R t) (j t))] at he
  exact ⟨by convert hm using 1; ring,by convert hb using 1; ring,by convert he using 1; ring⟩

end
end HomogeneousRanders
