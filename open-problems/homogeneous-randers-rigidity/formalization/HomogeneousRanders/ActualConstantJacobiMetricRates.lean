import HomogeneousRanders.ActualFixedFlagNormalOperator

/-! For constant unit flag curvature, the true metric pairings
of a normal Jacobi field and its canonical covariant derivative
satisfy the three closed scalar differential equations. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff

theorem actualConstantJacobiMetricRates {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (γ J : ℝ → Vec ι) (hγ : UnitGeodesic n F γ)
    (hJ : NormalJacobi n F γ J) (hK : ConstantFlag n F 1)
    (t : ℝ) (ht : γ t∈C.X '' C.U) :
    let q := fun r => C.Y (γ r)
    let v := deriv q
    let j := fun r => fderiv ℝ C.Y (γ r) (J r)
    let L := chartEnergy F C
    let G := fun r => gMatrix L (q r) (v r)
    let N := fun r => sprayVerticalMatrix L (q r) (v r)
    let D := covariantFieldValue N j
    let A := fun r => bilinear (G r) (j r) (j r)
    let B := fun r => bilinear (G r) (D r) (j r)
    let E := fun r => bilinear (G r) (D r) (D r)
    HasDerivAt A (2*B t) t ∧ HasDerivAt B (E t-A t) t ∧
      HasDerivAt E (-2*B t) t := by
  let q := fun r => C.Y (γ r)
  let v := deriv q
  let j := fun r => fderiv ℝ C.Y (γ r) (J r)
  let L := chartEnergy F C
  let G := fun r => gMatrix L (q r) (v r)
  let N := fun r => sprayVerticalMatrix L (q r) (v r)
  let D := covariantFieldValue N j
  let A := fun r => bilinear (G r) (j r) (j r)
  let B := fun r => bilinear (G r) (D r) (j r)
  let E := fun r => bilinear (G r) (D r) (D r)
  obtain ⟨hqt,hqS,_,hvt⟩ := geodesicChartVelocity F C γ hγ t ht
  have hq : HasDerivAt q (v t) t := (hqS.differentiableAt (by simp)).hasDerivAt
  have hv : HasDerivAt v ((-2:ℝ) • spray L (q t) (v t)) t := by
    have hd : ContDiffAt ℝ (⊤ : ℕ∞) v t := (hqS.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
    have he : deriv v t = (-2:ℝ) • spray L (q t) (v t) := hγ.2.2 C t ht
    rw [←he]
    exact (hd.differentiableAt (by simp)).hasDerivAt
  have hG : ∀ i j, HasDerivAt (fun r => G r i j)
      (((N t).transpose*G t+G t*N t) i j) t := by
    intro i j
    have h := chartMetricEntryAlongGeodesic L q v t i j hq hv
      (actualChartEnergyJointSmooth F C (q t) (v t) hqt hvt)
    rw [←actualCanonicalMetricAlongGeodesic F C q v t hqt hvt hq hv] at h
    exact h
  have hj : HasDerivAt j (deriv j t) t :=
    ((actualChartJacobiSmooth F C γ J hγ hJ t ht).differentiableAt (by simp)).hasDerivAt
  have hD0 := actualCanonicalJacobiCovariantDerivative F C γ J hγ hJ t ht
  have hr := actualUnitFlagNormalOperator F C γ hγ 1 hK t ht (j t)
    (actualChartJacobiNormal F C γ J hγ hJ t ht)
  change matrixAct (curvatureMatrix L (q t) (v t)) (j t)=(1:ℝ) • j t at hr
  have hD : HasDerivAt D (-matrixAct (N t) (D t)-j t) t := by
    change HasDerivAt D (-matrixAct (N t) (D t)-matrixAct (curvatureMatrix L (q t) (v t)) (j t)) t at hD0
    rw [hr,one_smul] at hD0
    exact hD0
  have hGsym : (G t).transpose=G t := actualChartMetricSymmetric F C (q t) (v t) hqt hvt
  have hDdef : deriv j t+matrixAct (N t) (j t)=D t := rfl
  have hDcov : (-matrixAct (N t) (D t)-j t)+matrixAct (N t) (D t)= -j t := by abel
  have hA := covariantMetricDerivative G (N t) j j t _ _ hG hj hj
  rw [hDdef,bilinearSymmetric (G t) hGsym (j t) (D t)] at hA
  have hB := covariantMetricDerivative G (N t) D j t _ _ hG hD hj
  rw [hDcov,hDdef,←neg_one_smul ℝ (j t),bilinearSmulFirst] at hB
  have hE := covariantMetricDerivative G (N t) D D t _ _ hG hD hD
  rw [hDcov,←neg_one_smul ℝ (j t),bilinearSmulFirst,bilinearSmulSecondActual,
    bilinearSymmetric (G t) hGsym (j t) (D t)] at hE
  exact ⟨by convert hA using 1; ring,
    by convert hB using 1; ring,by convert hE using 1; ring⟩

end
end HomogeneousRanders
