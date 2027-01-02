import HomogeneousRanders.ActualAmbientCovariantField

/-! The four mixed metric pairings of two genuine normal Jacobi
fields obey the exact scalar Jacobi first-order system. The
fields and their covariant derivatives are represented in the
original ambient tangent space, and all rates come from the
actual compatible canonical connection and normal curvature. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

def actualJacobiMetricPair {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (γ J K : ℝ → Vec ι) (t : ℝ) : ℝ :=
  fibreHessian F.F (γ t) (deriv γ t) (J t) (K t)

theorem actualChartCovariantMetricRatesScalar {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (γ J K : ℝ → Vec ι) (hγ : UnitGeodesic n F γ)
    (hJ : NormalJacobi n F γ J) (hK : NormalJacobi n F γ K)
    (t : ℝ) (ht : γ t∈C.X '' C.U) (κ : ℝ)
    (hκ : ∀ w, bilinear (gMatrix (chartEnergy F C) (C.Y (γ t))
        (deriv (fun r => C.Y (γ r)) t))
      (deriv (fun r => C.Y (γ r)) t) w=0 →
      matrixAct (curvatureMatrix (chartEnergy F C) (C.Y (γ t))
        (deriv (fun r => C.Y (γ r)) t)) w=κ • w) :
    let q := fun r => C.Y (γ r)
    let v := deriv q
    let j := fun r => fderiv ℝ C.Y (γ r) (J r)
    let k := fun r => fderiv ℝ C.Y (γ r) (K r)
    let L := chartEnergy F C
    let G := fun r => gMatrix L (q r) (v r)
    let D := fun r => coordinateCovariantAt L q v j r
    let E := fun r => coordinateCovariantAt L q v k r
    let M := fun r => bilinear (G r) (j r) (k r)
    let A := fun r => bilinear (G r) (D r) (k r)
    let B := fun r => bilinear (G r) (j r) (E r)
    let Cc := fun r => bilinear (G r) (D r) (E r)
    HasDerivAt M (A t+B t) t ∧ HasDerivAt A (Cc t-κ*M t) t ∧
      HasDerivAt B (Cc t-κ*M t) t ∧ HasDerivAt Cc (-κ*(A t+B t)) t := by
  let q := fun r => C.Y (γ r)
  let v := deriv q
  let j := fun r => fderiv ℝ C.Y (γ r) (J r)
  let k := fun r => fderiv ℝ C.Y (γ r) (K r)
  let L := chartEnergy F C
  let G := fun r => gMatrix L (q r) (v r)
  let N := fun r => sprayVerticalMatrix L (q r) (v r)
  let D := fun r => coordinateCovariantAt L q v j r
  let E := fun r => coordinateCovariantAt L q v k r
  obtain ⟨hqt,hqs,_,hvt⟩ := geodesicChartVelocity F C γ hγ t ht
  have hq : HasDerivAt q (v t) t := (hqs.differentiableAt (by simp)).hasDerivAt
  have hv : HasDerivAt v ((-2:ℝ) • spray L (q t) (v t)) t := by
    have hd : ContDiffAt ℝ (⊤ : ℕ∞) v t := (hqs.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
    have he : deriv v t = (-2:ℝ) • spray L (q t) (v t) := hγ.2.2 C t ht
    rw [←he]
    exact (hd.differentiableAt (by simp)).hasDerivAt
  have hG : ∀ i j, HasDerivAt (fun r => G r i j)
      (((N t).transpose*G t+G t*N t) i j) t := by
    intro i l
    have h := chartMetricEntryAlongGeodesic L q v t i l hq hv
      (actualChartEnergyJointSmooth F C (q t) (v t) hqt hvt)
    rw [←actualCanonicalMetricAlongGeodesic F C q v t hqt hvt hq hv] at h
    exact h
  have hj := ((actualChartJacobiSmooth F C γ J hγ hJ t ht).differentiableAt (by simp)).hasDerivAt
  have hk := ((actualChartJacobiSmooth F C γ K hγ hK t ht).differentiableAt (by simp)).hasDerivAt
  have hDj := actualCoordinateCovariantJacobiRate F C γ J hγ hJ t ht
  have hDk := actualCoordinateCovariantJacobiRate F C γ K hγ hK t ht
  have hjκ := hκ (j t) (actualChartJacobiNormal F C γ J hγ hJ t ht)
  have hkκ := hκ (k t) (actualChartJacobiNormal F C γ K hγ hK t ht)
  dsimp only at hDj hDk
  dsimp only [j] at hjκ
  dsimp only [k] at hkκ
  have hD : HasDerivAt D (-matrixAct (N t) (D t)-κ • j t) t := by
    rw [actualSprayVerticalMatrixAction F C (q t) (v t) (D t) hqt hvt]
    rwa [hjκ] at hDj
  have hE : HasDerivAt E (-matrixAct (N t) (E t)-κ • k t) t := by
    rw [actualSprayVerticalMatrixAction F C (q t) (v t) (E t) hqt hvt]
    rwa [hkκ] at hDk
  have hDj0 : deriv j t+matrixAct (N t) (j t)=D t := by
    rw [actualSprayVerticalMatrixAction F C (q t) (v t) (j t) hqt hvt]
    rfl
  have hDk0 : deriv k t+matrixAct (N t) (k t)=E t := by
    rw [actualSprayVerticalMatrixAction F C (q t) (v t) (k t) hqt hvt]
    rfl
  have hDcov : (-matrixAct (N t) (D t)-κ • j t)+matrixAct (N t) (D t)=(-κ) • j t := by
    rw [neg_smul];abel
  have hEcov : (-matrixAct (N t) (E t)-κ • k t)+matrixAct (N t) (E t)=(-κ) • k t := by
    rw [neg_smul];abel
  have hm := covariantMetricDerivative G (N t) j k t _ _ hG hj hk
  have ha := covariantMetricDerivative G (N t) D k t _ _ hG hD hk
  have hb := covariantMetricDerivative G (N t) j E t _ _ hG hj hE
  have hc := covariantMetricDerivative G (N t) D E t _ _ hG hD hE
  rw [hDj0,hDk0] at hm
  rw [hDcov,hDk0,bilinearSmulFirst] at ha
  rw [hDj0,hEcov,bilinearSmulSecondActual] at hb
  rw [hDcov,hEcov,bilinearSmulFirst,bilinearSmulSecondActual] at hc
  exact ⟨hm,by convert ha using 1; ring,by convert hb using 1; ring,
    by convert hc using 1; ring⟩

end
end HomogeneousRanders
