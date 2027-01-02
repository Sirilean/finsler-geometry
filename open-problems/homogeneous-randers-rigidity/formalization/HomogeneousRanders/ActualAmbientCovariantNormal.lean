import HomogeneousRanders.ActualGlobalJacobiPairRates
import HomogeneousRanders.CanonicalSprayHomogeneity

/-! The actual ambient covariant derivative of a smooth normal
Jacobi field is itself smooth, tangent, and normal. In the
actual chart this is differentiation of g(v,J)=0 using the
true parallel velocity from the homogeneous canonical spray. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

theorem actualCoordinateCovariantSmooth {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (γ J : ℝ → Vec ι) (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J)
    (t : ℝ) (ht : γ t∈C.X '' C.U) :
    let q := fun r => C.Y (γ r)
    let j := fun r => fderiv ℝ C.Y (γ r) (J r)
    ContDiffAt ℝ ∞ (fun r => coordinateCovariantAt (chartEnergy F C) q (deriv q) j r) t := by
  let q := fun r => C.Y (γ r)
  let v := deriv q
  let j := fun r => fderiv ℝ C.Y (γ r) (J r)
  let L := chartEnergy F C
  let N := fun r => sprayVerticalMatrix L (q r) (v r)
  let D := fun r => coordinateCovariantAt L q v j r
  obtain ⟨hqt,hqs,_,hvt⟩ := geodesicChartVelocity F C γ hγ t ht
  have hvs : ContDiffAt ℝ ∞ v t := (hqs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  have hjs := actualChartJacobiSmooth F C γ J hγ hJ t ht
  have hN : ∀ i l, ContDiffAt ℝ ∞ (fun r => N r i l) t := by
    intro i l
    have hS := (contDiffAt_pi.1 (actualCanonicalSpraySmooth F C (q t) (v t) hqt hvt)) i
    have hn := localSmoothPartialY (sprayComp L i) (q t) (v t) hS l
    exact hn.comp t (hqs.prodMk hvs)
  have hD : ContDiffAt ℝ ∞ (covariantFieldValue N j) t := by
    unfold covariantFieldValue
    have hdd : ContDiffAt ℝ ∞ (deriv j) t := (hjs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
    apply hdd.add
    unfold matrixAct
    apply contDiffAt_pi.mpr
    intro i
    exact ContDiffAt.sum (fun l _ => (hN i l).mul (contDiffAt_pi.mp hjs l))
  obtain ⟨U,hU,hCU⟩ := C.relativelyOpen
  have hUt : γ t∈U := by rw [hCU] at ht;exact ht.1
  have he : covariantFieldValue N j=ᶠ[nhds t] D := by
    filter_upwards [hγ.1.continuous.continuousAt.eventually (hU.mem_nhds hUt)] with r hr
    have hr' : γ r∈C.X '' C.U := by rw [hCU];exact ⟨hr,(hγ.2.1 r).1⟩
    obtain ⟨hqr,_,_,hvr⟩ := geodesicChartVelocity F C γ hγ r hr'
    exact (actualCoordinateCovariantEq F C q v j r hqr hvr).symm
  exact hD.congr_of_eventuallyEq he.symm

theorem actualAmbientCovariantSmooth {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (γ J : ℝ → Vec ι)
    (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J)
    (hAtlas : HasAtlas (ι:=ι) n) :
    ContDiff ℝ ∞ (actualAmbientCovariant F γ J hγ hAtlas) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  let C := actualCurveChosenChart hAtlas γ (fun r => (hγ.2.1 r).1) t
  have ht := actualCurveChosenChartMember hAtlas γ (fun r => (hγ.2.1 r).1) t
  let q := fun r => C.Y (γ r)
  let j := fun r => fderiv ℝ C.Y (γ r) (J r)
  obtain ⟨hqt,hqs,_,_⟩ := geodesicChartVelocity F C γ hγ t ht
  have hA := ((C.smoothX.contDiffAt (C.openU.mem_nhds hqt)).fderiv_right (by simp)).comp t hqs
  have hD := actualCoordinateCovariantSmooth F C γ J hγ hJ t ht
  have hs : ContDiffAt ℝ ∞ (chartAmbientCovariant F C γ J) t := hA.clm_apply hD
  obtain ⟨U,hU,hCU⟩ := C.relativelyOpen
  have hUt : γ t∈U := by rw [hCU] at ht;exact ht.1
  have he : chartAmbientCovariant F C γ J=ᶠ[nhds t] actualAmbientCovariant F γ J hγ hAtlas := by
    filter_upwards [hγ.1.continuous.continuousAt.eventually (hU.mem_nhds hUt)] with r hr
    have hr' : γ r∈C.X '' C.U := by rw [hCU];exact ⟨hr,(hγ.2.1 r).1⟩
    exact (actualAmbientCovariantRegistration F C γ J hγ hJ hAtlas r hr').symm
  exact hs.congr_of_eventuallyEq he.symm

theorem actualCoordinateCovariantNormal {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (γ J : ℝ → Vec ι) (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J)
    (t : ℝ) (ht : γ t∈C.X '' C.U) :
    let q := fun r => C.Y (γ r)
    let v := deriv q
    let j := fun r => fderiv ℝ C.Y (γ r) (J r)
    let L := chartEnergy F C
    bilinear (gMatrix L (q t) (v t)) (v t) (coordinateCovariantAt L q v j t)=0 := by
  let q := fun r => C.Y (γ r)
  let v := deriv q
  let j := fun r => fderiv ℝ C.Y (γ r) (J r)
  let L := chartEnergy F C
  let G := fun r => gMatrix L (q r) (v r)
  let N := fun r => sprayVerticalMatrix L (q r) (v r)
  obtain ⟨hqt,hqs,_,hvt⟩ := geodesicChartVelocity F C γ hγ t ht
  have hq : HasDerivAt q (v t) t := (hqs.differentiableAt (by simp)).hasDerivAt
  have hv : HasDerivAt v ((-2:ℝ) • spray L (q t) (v t)) t := by
    have hd : ContDiffAt ℝ (⊤ : ℕ∞) v t := (hqs.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
    have he : deriv v t = (-2:ℝ) • spray L (q t) (v t) := hγ.2.2 C t ht
    rw [←he]
    exact (hd.differentiableAt (by simp)).hasDerivAt
  have hG : ∀ i l, HasDerivAt (fun r => G r i l)
      (((N t).transpose*G t+G t*N t) i l) t := by
    intro i l
    have h := chartMetricEntryAlongGeodesic L q v t i l hq hv
      (actualChartEnergyJointSmooth F C (q t) (v t) hqt hvt)
    rw [←actualCanonicalMetricAlongGeodesic F C q v t hqt hvt hq hv] at h
    exact h
  have hj := ((actualChartJacobiSmooth F C γ J hγ hJ t ht).differentiableAt (by simp)).hasDerivAt
  have h := covariantMetricDerivative G (N t) v j t _ _ hG hv hj
  have hvel : (-2:ℝ) • spray L (q t) (v t)+matrixAct (N t) (v t)=0 := by
    rw [actualCanonicalSprayEuler F C (q t) (v t) hqt hvt,←add_smul]
    norm_num
  rw [hvel] at h
  -- The first bilinear term vanishes directly because it has zero first vector.
  have h0 : bilinear (G t) 0 (j t)=0 := by simp [bilinear]
  rw [h0,zero_add,actualSprayVerticalMatrixAction F C (q t) (v t) (j t) hqt hvt] at h
  obtain ⟨U,hU,hCU⟩ := C.relativelyOpen
  have hUt : γ t∈U := by rw [hCU] at ht;exact ht.1
  have he : (fun r => bilinear (G r) (v r) (j r))=ᶠ[nhds t] (fun _ => (0:ℝ)) := by
    filter_upwards [hγ.1.continuous.continuousAt.eventually (hU.mem_nhds hUt)] with r hr
    have hr' : γ r∈C.X '' C.U := by rw [hCU];exact ⟨hr,(hγ.2.1 r).1⟩
    exact actualChartJacobiNormal F C γ J hγ hJ r hr'
  exact h.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq he)

theorem actualAmbientCovariantNormal {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (γ J : ℝ → Vec ι)
    (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J)
    (hAtlas : HasAtlas (ι:=ι) n) (t : ℝ) :
    fibreHessian F.F (γ t) (deriv γ t) (deriv γ t)
      (actualAmbientCovariant F γ J hγ hAtlas t)=0 := by
  let C := actualCurveChosenChart hAtlas γ (fun r => (hγ.2.1 r).1) t
  have ht := actualCurveChosenChartMember hAtlas γ (fun r => (hγ.2.1 r).1) t
  let q := fun r => C.Y (γ r)
  let j := fun r => fderiv ℝ C.Y (γ r) (J r)
  obtain ⟨hqt,_,hvel,_⟩ := geodesicChartVelocity F C γ hγ t ht
  have h := actualCoordinateCovariantNormal F C γ J hγ hJ t ht
  dsimp only at h
  rw [actualChartPairAmbientRegistration F C γ hγ t ht,hvel] at h
  rw [actualAmbientCovariantRegistration F C γ J hγ hJ hAtlas t ht]
  exact h

end
end HomogeneousRanders
