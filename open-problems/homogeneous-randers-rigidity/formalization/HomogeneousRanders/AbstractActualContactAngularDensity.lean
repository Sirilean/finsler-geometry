import HomogeneousRanders.AbstractActualContactAngularJacobian
import HomogeneousRanders.ActualContactRadialDisintegration

/-! Actual arbitrary-atlas radial density factor and disintegration.
The degree-zero Hessian and exact radial Jacobian give r^m,
so the weighted shell separates into actual angular density
times a universal positive radial constant. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal BigOperators
universe u v
variable {m : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas (m+1) M I)

set_option linter.unusedSectionVars false in
theorem abstractActualContactRadialDensityFactor (i : I)
    (q v : Vec (Fin (m+1))) (hq : q∈(A.chart i).target) (hv : v≠0)
    (j : PhaseIndex (m+1)) (D : Matrix (PhaseIndex (m+1)) (PhaseIndex (m+1)) ℝ)
    (r : ℝ) (hr : 0<r) :
    |(contactRadialRowScale (m+1) r*D*contactRadialColumnScale j r).det| * 
      |(gMatrix (abstractAtlasEnergy A i) q (r • v)).det|=
    r^((m+1)-1)*(|D.det| * |(gMatrix (abstractAtlasEnergy A i) q v).det|) := by
  rw [contactRadialJacobianAbs (by omega : 1≤m+1) j D r hr,abstractAtlasGScale A i q v hq hv r hr]
  ring

def abstractContactAngularDensity
    (i : I) (s : ℝ)
    (q : Vec (Fin (m+1))) (u : Vec (Fin m)) : ℝ≥0∞ :=
  let z : ChartPhase (m+1) := (q,Fin.cons 1 u)
  let B := abstractContactRadialCoordinateMap A i s
  ENNReal.ofReal |(fderiv ℝ B z).det| * abstractChartContactDensity A i (B z)

theorem abstractActualContactRadialCoordinateDensity
    (i : I) (s : ℝ) (hs : s*s=1)
    (q : Vec (Fin (m+1))) (u : Vec (Fin m)) (hq : q∈(A.chart i).target)
    (r : ℝ) (hr : 0<r) :
    let B := abstractContactRadialCoordinateMap A i s
    let z : ChartPhase (m+1) := (q,Fin.cons r u)
    ENNReal.ofReal |(fderiv ℝ B z).det| * abstractChartContactDensity A i (B z)=
      ENNReal.ofReal (r^m)*abstractContactAngularDensity A i s q u := by
  let B := abstractContactRadialCoordinateMap A i s
  let z₁ : ChartPhase (m+1) := (q,Fin.cons 1 u)
  let z : ChartPhase (m+1) := (q,Fin.cons r u)
  let a := abstractContactAngularUnit A i s q u
  have ha := abstractContactAngularUnitNorm A i s hs q u hq
  change A.norm i q a=1 at ha
  have han : a≠0 := by
    intro h
    rw [h] at ha
    rw [A.normZero i q hq] at ha
    norm_num at ha
  have hz : contactInputRadiusScale r z₁=z := by
    apply Prod.ext
    · rfl
    · funext i
      refine Fin.cases ?_ (fun j=>?_) i <;> simp [contactInputRadiusScale,z₁,z]
  have hzB : B z=(q,r • a) := by simp [B,z,abstractContactRadialCoordinateMap,a]
  have hz₁B : B z₁=(q,a) := by simp [B,z₁,abstractContactRadialCoordinateMap,a]
  have hJ := abstractContactRadialCoordinateJacobian A i s hs z₁ hq r hr
  change phaseLinearMatrix (fderiv ℝ B (contactInputRadiusScale r z₁))=
    contactRadialRowScale (m+1) r*phaseLinearMatrix (fderiv ℝ B z₁)*
      contactRadialColumnScale (Sum.inr 0) r at hJ
  rw [hz] at hJ
  have h := abstractActualContactRadialDensityFactor A i q a hq han
    (Sum.inr 0) (phaseLinearMatrix (fderiv ℝ B z₁)) r hr
  rw [←hJ,actualPhaseLinearMatrixDet,actualPhaseLinearMatrixDet,show m+1-1=m by omega] at h
  change ENNReal.ofReal |(fderiv ℝ B z).det| * abstractChartContactDensity A i (B z)=
    ENNReal.ofReal (r^m)*abstractContactAngularDensity A i s q u
  change ENNReal.ofReal |(fderiv ℝ B z).det| *
      ENNReal.ofReal |(gMatrix (abstractAtlasEnergy A i) (B z).1 (B z).2).det|=
    ENNReal.ofReal (r^m) * (ENNReal.ofReal |(fderiv ℝ B z₁).det| *
      ENNReal.ofReal |(gMatrix (abstractAtlasEnergy A i) (B z₁).1 (B z₁).2).det|)
  rw [hzB,hz₁B]
  simpa only [ENNReal.ofReal_mul (abs_nonneg _),ENNReal.ofReal_mul (pow_nonneg hr.le _)] using
    congrArg ENNReal.ofReal h

theorem abstractContactRadialMapInjectiveOn
    (i : I) (s : ℝ) (hs : s*s=1)
    (U : Set (ChartPhase (m+1))) (hU : ∀ z∈U,z.1∈(A.chart i).target ∧ 0<z.2 0) :
    InjOn (abstractContactRadialCoordinateMap A i s) U := by
  intro z hz w hw h
  have hh := congrArg (abstractContactRadialCoordinateInverse A i s) h
  rwa [abstractContactRadialCoordinateLeftInverse A i s hs z (hU z hz).1 (hU z hz).2,
    abstractContactRadialCoordinateLeftInverse A i s hs w (hU w hw).1 (hU w hw).2] at hh

theorem abstractActualContactRadialChartMeasure
    (i : I) (s : ℝ) (hs : s*s=1)
    (U : Set (ChartPhase (m+1))) (hU : MeasurableSet U)
    (hS : ∀ z∈U,z.1∈(A.chart i).target ∧ 0<z.2 0) :
    (∫⁻ z in abstractContactRadialCoordinateMap A i s '' U,abstractChartContactDensity A i z)=
      ∫⁻ z in U,ENNReal.ofReal ((z.2 0)^m)*abstractContactAngularDensity A i s z.1 (fun i=>z.2 i.succ) := by
  letI : Measure.IsAddHaarMeasure (volume : Measure (Vec (Fin (m+1)))) :=
    isAddHaarMeasure_volume_pi (Fin (m+1))
  letI : Measure.IsAddHaarMeasure (volume : Measure (ChartPhase (m+1))) := by
    change Measure.IsAddHaarMeasure ((volume : Measure (Vec (Fin (m+1)))).prod
      (volume : Measure (Vec (Fin (m+1)))))
    infer_instance
  rw [MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure (ChartPhase (m+1))) hU
    (fun z hz=>((abstractContactRadialCoordinateMapSmooth A i s hs z (hS z hz).1).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt)
    (abstractContactRadialMapInjectiveOn A i s hs U hS) (abstractChartContactDensity A i)]
  apply setLIntegral_congr_fun hU
  intro z hz
  have he : (z.1,Fin.cons (z.2 0) (fun i : Fin m=>z.2 i.succ))=z := by
    apply Prod.ext
    · rfl
    · funext j
      refine Fin.cases ?_ (fun i=>?_) j <;> rfl
  have h := abstractActualContactRadialCoordinateDensity A i s hs z.1 (fun i=>z.2 i.succ)
    (hS z hz).1 (z.2 0) (hS z hz).2
  rwa [he] at h
theorem abstractActualContactShellAngularDisintegration
    (i : I) (s : ℝ) (hs : s*s=1)
    (V : Set (ContactAngularCoordinates m)) (hV : MeasurableSet V)
    (hQ : ∀ a∈V,a.1∈(A.chart i).target)
    (J : Set ℝ) (hJ : MeasurableSet J) (hR : ∀ r∈J,0<r)
    (hD : AEMeasurable (fun a : ContactAngularCoordinates m=>abstractContactAngularDensity A i s a.1 a.2)
      ((volume : Measure (ContactAngularCoordinates m)).restrict V)) :
    (∫⁻ z in abstractContactRadialCoordinateMap A i s '' (contactRadiusProductEquiv m '' (V ×ˢ J)),
      abstractChartContactDensity A i z)=
      (∫⁻ a in V,abstractContactAngularDensity A i s a.1 a.2) *
        ∫⁻ r in J,ENNReal.ofReal (r^m) := by
  let E := contactRadiusProductEquiv m
  let U := E '' (V ×ˢ J)
  have hU : MeasurableSet U := E.measurableEmbedding.measurableSet_image' (hV.prod hJ)
  have hS : ∀ z∈U,z.1∈(A.chart i).target ∧ 0<z.2 0 := by
    rintro z ⟨a,ha,rfl⟩
    rw [contactRadiusProductEquivApply]
    exact ⟨hQ _ ha.1,by simpa using hR _ ha.2⟩
  rw [abstractActualContactRadialChartMeasure A i s hs U hU hS]
  rw [←(contactRadiusProductEquivVolume m).setLIntegral_comp_emb E.measurableEmbedding
    (fun z=>ENNReal.ofReal ((z.2 0)^m)*abstractContactAngularDensity A i s z.1
      (fun i=>z.2 i.succ)) (V ×ˢ J)]
  have hf : (fun z : ContactAngularCoordinates m × ℝ=>
      ENNReal.ofReal (((E z).2 0)^m)*abstractContactAngularDensity A i s (E z).1
        (fun i=>(E z).2 i.succ))=
      (fun z=>abstractContactAngularDensity A i s z.1.1 z.1.2 * ENNReal.ofReal (z.2^m)) := by
    funext z
    rw [contactRadiusProductEquivApply]
    simp [mul_comm]
  rw [hf,Measure.volume_eq_prod,←Measure.prod_restrict]
  exact lintegral_prod_mul hD (show AEMeasurable (fun r : ℝ=>ENNReal.ofReal (r^m))
    ((volume : Measure ℝ).restrict J) by fun_prop)

end
end HomogeneousRanders
