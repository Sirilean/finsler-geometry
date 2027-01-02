import HomogeneousRanders.ActualContactRadialDisintegration

/-! The angular density from the genuine Legendre and radial
coordinate maps is locally continuous and hence measurable on each
actual coordinate patch. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

theorem actualChartSymplecticDensityContinuousAt {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) :
    ContinuousAt (actualChartSymplecticDensity F C) (q,v) := by
  have hL := actualChartEnergyJointSmooth F C q v hq hv
  have hg : ∀ i j,ContDiffAt ℝ ∞ (fun z : ChartPhase n=>
      gMatrix (chartEnergy F C) z.1 z.2 i j) (q,v) := by
    intro i j
    exact localSmoothPartialY (fun a b=>dY (chartEnergy F C) a b i) q v
      (localSmoothPartialY (chartEnergy F C) q v hL i) j
  have hD := (smoothMatrixDet (fun z : ChartPhase n=>gMatrix (chartEnergy F C) z.1 z.2)
    (q,v) hg).continuousAt
  exact ENNReal.continuous_ofReal.continuousAt.comp hD.abs

theorem contactRadialJacobianContinuousAt {ι : Type*} [Fintype ι] {m : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι (m+1)) (s : ℝ) (hs : s*s=1)
    (z : ChartPhase (m+1)) (hz : z.1∈C.U) :
    ContinuousAt (fun z=>(fderiv ℝ (contactRadialCoordinateMap F C s) z).det) z := by
  have h := (contactRadialCoordinateMapSmooth F C s hs z hz).fderiv_right (m:=∞) (by simp)
  have H : ∀ i j : PhaseIndex (m+1),ContinuousAt (fun z=>
      phaseLinearMatrix (fderiv ℝ (contactRadialCoordinateMap F C s) z) i j) z := by
    intro i j
    have he := (h.clm_apply (contDiffAt_const :
      ContDiffAt ℝ ∞ (fun _ : ChartPhase (m+1)=>phaseBasis j) z)).continuousAt
    cases i with
    | inl i => exact (continuous_apply i).continuousAt.comp he.fst
    | inr i => exact (continuous_apply i).continuousAt.comp he.snd
  simp only [←actualPhaseLinearMatrixDet]
  classical
  simp only [Matrix.det_apply']
  fun_prop

theorem actualContactAngularDensityContinuousOn {ι : Type*} [Fintype ι] {m : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι (m+1)) (s : ℝ) (hs : s*s=1) :
    ContinuousOn (fun a : ContactAngularCoordinates m=>contactAngularDensity F C s a.1 a.2)
      {a | a.1∈C.U} := by
  intro a ha
  let Z : ContactAngularCoordinates m→ChartPhase (m+1) := fun a=>(a.1,Fin.cons 1 a.2)
  let B := contactRadialCoordinateMap F C s
  have hZ : ContinuousAt Z a := by
    apply continuousAt_fst.prodMk
    apply continuousAt_pi.mpr
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · exact continuousAt_const
    · exact (continuous_apply j).continuousAt.comp continuousAt_snd
  have hz : (Z a).1∈C.U := ha
  have han : contactAngularUnit F C s a.1 a.2≠0 := by
    have hU := contactAngularUnitNorm F C s hs a.1 a.2 ha
    intro e
    rw [e] at hU
    simp [contactChartRadius,F.zero _ (C.sphereImage _ ha)] at hU
  have hb : B (Z a)=(a.1,contactAngularUnit F C s a.1 a.2) := by
    simp [B,Z,contactRadialCoordinateMap]
  have hD := (contactRadialJacobianContinuousAt F C s hs (Z a) hz).comp hZ
  have hV := (contactRadialCoordinateMapSmooth F C s hs (Z a) hz).continuousAt.comp hZ
  have hG := actualChartSymplecticDensityContinuousAt F C a.1
    (contactAngularUnit F C s a.1 a.2) ha han
  rw [←hb] at hG
  have hW := hG.comp (f := B ∘ Z) hV
  apply ContinuousAt.continuousWithinAt
  exact ENNReal.Tendsto.mul (ENNReal.continuous_ofReal.continuousAt.comp hD.abs).tendsto
    (Or.inr ENNReal.ofReal_ne_top) hW.tendsto (Or.inr ENNReal.ofReal_ne_top)

theorem actualContactAngularDensityAEMeasurable {ι : Type*} [Fintype ι] {m : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι (m+1)) (s : ℝ) (hs : s*s=1)
    (A : Set (ContactAngularCoordinates m)) (hA : MeasurableSet A)
    (hQ : ∀ a∈A,a.1∈C.U) :
    AEMeasurable (fun a : ContactAngularCoordinates m=>contactAngularDensity F C s a.1 a.2)
      ((volume : Measure (ContactAngularCoordinates m)).restrict A) := by
  classical
  let f := fun a : ContactAngularCoordinates m=>contactAngularDensity F C s a.1 a.2
  let g := A.piecewise f (fun _=>0)
  have hC : ContinuousOn f A := (actualContactAngularDensityContinuousOn F C s hs).mono hQ
  have hg : Measurable g := hC.measurable_piecewise continuous_const.continuousOn hA
  refine hg.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem hA] with a ha
  exact Set.piecewise_eq_of_mem _ _ _ ha

theorem actualContactShellAngularDisintegrationExact {ι : Type*} [Fintype ι] {m : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι (m+1)) (s : ℝ) (hs : s*s=1)
    (A : Set (ContactAngularCoordinates m)) (hA : MeasurableSet A)
    (hQ : ∀ a∈A,a.1∈C.U)
    (I : Set ℝ) (hI : MeasurableSet I) (hR : ∀ r∈I,0<r) :
    (∫⁻ z in contactRadialCoordinateMap F C s '' (contactRadiusProductEquiv m '' (A ×ˢ I)),
      actualChartSymplecticDensity F C z)=
      (∫⁻ a in A,contactAngularDensity F C s a.1 a.2) *
        ∫⁻ r in I,ENNReal.ofReal (r^m) :=
  actualContactShellAngularDisintegration F C s hs A hA hQ I hI hR
    (actualContactAngularDensityAEMeasurable F C s hs A hA hQ)

end
end HomogeneousRanders
