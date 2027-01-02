import HomogeneousRanders.ActualGlobalJacobiPairRates
import HomogeneousRanders.ActualCurvatureSymmetry
import HomogeneousRanders.JacobiScalar

/-! Canonical metric first rate and Wronskian conservation,
without any scalar or constant curvature assumption. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

theorem actualChartCovariantMetricRatesUnrestricted {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (γ J K : ℝ → Vec ι) (hγ : UnitGeodesic n F γ)
    (hJ : NormalJacobi n F γ J) (hK : NormalJacobi n F γ K)
    (t : ℝ) (ht : γ t∈C.X '' C.U) :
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
    let _Cc := fun r => bilinear (G r) (D r) (E r)
    let _R := curvatureMatrix L (q t) (v t)
    HasDerivAt M (A t+B t) t ∧
      HasDerivAt (fun r=>A r-B r) 0 t := by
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
  let R := curvatureMatrix L (q t) (v t)
  have hD : HasDerivAt D (-matrixAct (N t) (D t)-matrixAct R (j t)) t := by
    rw [actualSprayVerticalMatrixAction F C (q t) (v t) (D t) hqt hvt]
    exact hDj
  have hE : HasDerivAt E (-matrixAct (N t) (E t)-matrixAct R (k t)) t := by
    rw [actualSprayVerticalMatrixAction F C (q t) (v t) (E t) hqt hvt]
    exact hDk
  have hDj0 : deriv j t+matrixAct (N t) (j t)=D t := by
    rw [actualSprayVerticalMatrixAction F C (q t) (v t) (j t) hqt hvt]
    rfl
  have hDk0 : deriv k t+matrixAct (N t) (k t)=E t := by
    rw [actualSprayVerticalMatrixAction F C (q t) (v t) (k t) hqt hvt]
    rfl
  have hDcov : (-matrixAct (N t) (D t)-matrixAct R (j t))+matrixAct (N t) (D t)=
      -matrixAct R (j t) := by abel
  have hEcov : (-matrixAct (N t) (E t)-matrixAct R (k t))+matrixAct (N t) (E t)=
      -matrixAct R (k t) := by abel
  have hm := covariantMetricDerivative G (N t) j k t _ _ hG hj hk
  have ha := covariantMetricDerivative G (N t) D k t _ _ hG hD hk
  have hb := covariantMetricDerivative G (N t) j E t _ _ hG hj hE
  rw [hDj0,hDk0] at hm
  rw [hDcov,hDk0,←neg_one_smul ℝ (matrixAct R (j t)),bilinearSmulFirst] at ha
  rw [hDj0,hEcov,←neg_one_smul ℝ (matrixAct R (k t)),bilinearSmulSecondActual] at hb
  have hGs : (G t).transpose=G t := actualChartMetricSymmetric F C _ _ hqt hvt
  have hGR : (G t*R).transpose=G t*R :=
    actualCanonicalCurvatureSelfAdjointAlongGeodesic F C q v t hqt hvt hq hv
  have hself : bilinear (G t) (matrixAct R (j t)) (k t)=bilinear (G t) (j t) (matrixAct R (k t)) := by
    rw [bilinearSymmetric (G t) hGs (matrixAct R (j t)) (k t),bilinearMatrixPairing,bilinearMatrixPairing,
      ←matrixActMulActual,←matrixActMulActual]
    rw [←bilinearMatrixPairing,←bilinearMatrixPairing]
    exact bilinearSymmetric (G t*R) hGR _ _
  refine ⟨hm,?_⟩
  convert ha.sub hb using 1
  rw [hself]
  ring

theorem actualGlobalJacobiWronskianRates {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (γ J K : ℝ → Vec ι)
    (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J) (hK : NormalJacobi n F γ K)
    (hAtlas : HasAtlas (ι:=ι) n) :
    let D := actualAmbientCovariant F γ J hγ hAtlas
    let E := actualAmbientCovariant F γ K hγ hAtlas
    let M := actualJacobiMetricPair F γ J K
    let A := actualJacobiMetricPair F γ D K
    let B := actualJacobiMetricPair F γ J E
    let _Cc := actualJacobiMetricPair F γ D E
    ∀ t, HasDerivAt M (A t+B t) t ∧ HasDerivAt (fun r=>A r-B r) 0 t := by
  let D := actualAmbientCovariant F γ J hγ hAtlas
  let E := actualAmbientCovariant F γ K hγ hAtlas
  let M := actualJacobiMetricPair F γ J K
  let A := actualJacobiMetricPair F γ D K
  let B := actualJacobiMetricPair F γ J E
  let Cc := actualJacobiMetricPair F γ D E
  dsimp only
  intro t
  let C := actualCurveChosenChart hAtlas γ (fun r => (hγ.2.1 r).1) t
  have ht := actualCurveChosenChartMember hAtlas γ (fun r => (hγ.2.1 r).1) t
  let q := fun r => C.Y (γ r)
  let v := deriv q
  let j := fun r => fderiv ℝ C.Y (γ r) (J r)
  let k := fun r => fderiv ℝ C.Y (γ r) (K r)
  let L := chartEnergy F C
  let G := fun r => gMatrix L (q r) (v r)
  let jD := fun r => coordinateCovariantAt L q v j r
  let kD := fun r => coordinateCovariantAt L q v k r
  let m := fun r => bilinear (G r) (j r) (k r)
  let a := fun r => bilinear (G r) (jD r) (k r)
  let b := fun r => bilinear (G r) (j r) (kD r)
  let c := fun r => bilinear (G r) (jD r) (kD r)
  obtain ⟨hm,hw⟩ := actualChartCovariantMetricRatesUnrestricted F C γ J K hγ hJ hK t ht
  obtain ⟨U,hU,hCU⟩ := C.relativelyOpen
  have hUt : γ t∈U := by rw [hCU] at ht;exact ht.1
  have hnear : ∀ᶠ r in nhds t, γ r∈C.X '' C.U := by
    filter_upwards [hγ.1.continuous.continuousAt.eventually (hU.mem_nhds hUt)] with r hr
    rw [hCU];exact ⟨hr,(hγ.2.1 r).1⟩
  have hreg : ∀ r, γ r∈C.X '' C.U →
      m r=M r ∧ a r=A r ∧ b r=B r ∧ c r=Cc r := by
    intro r hr
    have hJr := chartJacobiLiftActual F C γ J hJ r hr
    have hKr := chartJacobiLiftActual F C γ K hK r hr
    have hDr := actualAmbientCovariantRegistration F C γ J hγ hJ hAtlas r hr
    have hEr := actualAmbientCovariantRegistration F C γ K hγ hK hAtlas r hr
    change D r=fderiv ℝ C.X (q r) (jD r) at hDr
    change E r=fderiv ℝ C.X (q r) (kD r) at hEr
    have hm' := actualChartPairAmbientRegistration F C γ hγ r hr (j r) (k r)
    have ha' := actualChartPairAmbientRegistration F C γ hγ r hr (jD r) (k r)
    have hb' := actualChartPairAmbientRegistration F C γ hγ r hr (j r) (kD r)
    have hc' := actualChartPairAmbientRegistration F C γ hγ r hr (jD r) (kD r)
    dsimp only [j,k,q] at hm' ha' hb' hc' hJr hKr hEr hDr
    rw [hJr,hKr] at hm'
    rw [←hDr,hKr] at ha'
    rw [hJr,←hEr] at hb'
    rw [←hDr,←hEr] at hc'
    exact ⟨hm',ha',hb',hc'⟩
  have hem : m=ᶠ[nhds t] M := by
    filter_upwards [hnear] with r hr
    exact (hreg r hr).1
  have hea : a=ᶠ[nhds t] A := by
    filter_upwards [hnear] with r hr
    exact (hreg r hr).2.1
  have heb : b=ᶠ[nhds t] B := by
    filter_upwards [hnear] with r hr
    exact (hreg r hr).2.2.1
  have hec : c=ᶠ[nhds t] Cc := by
    filter_upwards [hnear] with r hr
    exact (hreg r hr).2.2.2
  change HasDerivAt m (a t+b t) t at hm
  change HasDerivAt (fun r=>a r-b r) 0 t at hw
  rw [hea.eq_of_nhds,heb.eq_of_nhds] at hm
  exact ⟨hm.congr_of_eventuallyEq hem.symm,hw.congr_of_eventuallyEq
    (by filter_upwards [hea,heb] with r ha hb;rw [ha,hb])⟩

end
end HomogeneousRanders
