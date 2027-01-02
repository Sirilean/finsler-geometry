import HomogeneousRanders.ActualContactRadialChartDerivative

/-! Actual radial chart change of variables and the exact
r^m factor of the symplectic volume density in dimension m+1.
The angular density is the value at F-radius one. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set MeasureTheory
open scoped ENNReal ContDiff

def contactAngularDensity {ι : Type*} [Fintype ι] {m : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι (m+1)) (s : ℝ)
    (q : Vec (Fin (m+1))) (u : Vec (Fin m)) : ℝ≥0∞ :=
  let z : ChartPhase (m+1) := (q,Fin.cons 1 u)
  let B := contactRadialCoordinateMap F C s
  ENNReal.ofReal |(fderiv ℝ B z).det| * actualChartSymplecticDensity F C (B z)

theorem actualContactRadialCoordinateDensity {ι : Type*} [Fintype ι] {m : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι (m+1)) (s : ℝ) (hs : s*s=1)
    (q : Vec (Fin (m+1))) (u : Vec (Fin m)) (hq : q∈C.U)
    (r : ℝ) (hr : 0<r) :
    let B := contactRadialCoordinateMap F C s
    let z : ChartPhase (m+1) := (q,Fin.cons r u)
    ENNReal.ofReal |(fderiv ℝ B z).det| * actualChartSymplecticDensity F C (B z)=
      ENNReal.ofReal (r^m)*contactAngularDensity F C s q u := by
  let B := contactRadialCoordinateMap F C s
  let z₁ : ChartPhase (m+1) := (q,Fin.cons 1 u)
  let z : ChartPhase (m+1) := (q,Fin.cons r u)
  let a := contactAngularUnit F C s q u
  have ha : contactChartRadius F C q a = 1 := contactAngularUnitNorm F C s hs q u hq
  have han : a≠0 := by
    intro h
    rw [h] at ha
    simp [contactChartRadius,F.zero _ (C.sphereImage _ hq)] at ha
  have hz : contactInputRadiusScale r z₁=z := by
    apply Prod.ext
    · rfl
    · funext i
      refine Fin.cases ?_ (fun j=>?_) i <;> simp [contactInputRadiusScale,z₁,z]
  have hzB : B z=(q,r • a) := by simp [B,z,contactRadialCoordinateMap,a]
  have hz₁B : B z₁=(q,a) := by simp [B,z₁,contactRadialCoordinateMap,a]
  have hJ := contactRadialCoordinateJacobian F C s hs z₁ hq r hr
  dsimp only at hJ
  rw [hz] at hJ
  have h := actualContactRadialDensityFactor (by omega : 1≤m+1) F C q a hq han
    (Sum.inr 0) (phaseLinearMatrix (fderiv ℝ B z₁)) r hr
  rw [←hJ,actualPhaseLinearMatrixDet,actualPhaseLinearMatrixDet,show m+1-1=m by omega] at h
  change ENNReal.ofReal |(fderiv ℝ B z).det| * actualChartSymplecticDensity F C (B z)=
    ENNReal.ofReal (r^m)*contactAngularDensity F C s q u
  change ENNReal.ofReal |(fderiv ℝ B z).det| * actualChartSymplecticDensity F C (B z) =
    ENNReal.ofReal (r^m) * (ENNReal.ofReal |(fderiv ℝ B z₁).det| * actualChartSymplecticDensity F C (B z₁))
  rw [hzB,hz₁B]
  unfold actualChartSymplecticDensity
  dsimp only
  rw [←ENNReal.ofReal_mul (abs_nonneg _),←ENNReal.ofReal_mul (abs_nonneg _),
    ←ENNReal.ofReal_mul (pow_nonneg hr.le _),h]

theorem contactRadialMapInjectiveOn {ι : Type*} [Fintype ι] {m : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι (m+1)) (s : ℝ) (hs : s*s=1)
    (U : Set (ChartPhase (m+1))) (hU : ∀ z∈U,z.1∈C.U ∧ 0<z.2 0) :
    InjOn (contactRadialCoordinateMap F C s) U := by
  intro z hz w hw h
  have hh := congrArg (contactRadialCoordinateInverse F C s) h
  rwa [contactRadialCoordinateLeftInverse F C s hs z (hU z hz).1 (hU z hz).2,
    contactRadialCoordinateLeftInverse F C s hs w (hU w hw).1 (hU w hw).2] at hh

theorem actualContactRadialChartMeasure {ι : Type*} [Fintype ι] {m : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι (m+1)) (s : ℝ) (hs : s*s=1)
    (U : Set (ChartPhase (m+1))) (hU : MeasurableSet U)
    (hS : ∀ z∈U,z.1∈C.U ∧ 0<z.2 0) :
    (∫⁻ z in contactRadialCoordinateMap F C s '' U,actualChartSymplecticDensity F C z)=
      ∫⁻ z in U,ENNReal.ofReal ((z.2 0)^m)*contactAngularDensity F C s z.1 (fun i=>z.2 i.succ) := by
  let μ := (volume : Measure (Fin (m+1) → ℝ))
  letI : Measure.IsAddHaarMeasure μ := (inferInstance : Measure.IsAddHaarMeasure (volume : Measure (Fin (m+1) → ℝ)))
  letI : Measure.IsAddHaarMeasure (volume : Measure (ChartPhase (m+1))) := (inferInstance : Measure.IsAddHaarMeasure (μ.prod μ))
  rw [MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure (ChartPhase (m+1))) hU
    (fun z hz=>((contactRadialCoordinateMapSmooth F C s hs z (hS z hz).1).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt)
    (contactRadialMapInjectiveOn F C s hs U hS) (actualChartSymplecticDensity F C)]
  apply setLIntegral_congr_fun hU
  intro z hz
  have he : (z.1,Fin.cons (z.2 0) (fun i : Fin m=>z.2 i.succ))=z := by
    apply Prod.ext
    · rfl
    · funext j
      refine Fin.cases ?_ (fun i=>?_) j <;> rfl
  have h := actualContactRadialCoordinateDensity F C s hs z.1 (fun i=>z.2 i.succ)
    (hS z hz).1 (z.2 0) (hS z hz).2
  rwa [he] at h

end
end HomogeneousRanders
