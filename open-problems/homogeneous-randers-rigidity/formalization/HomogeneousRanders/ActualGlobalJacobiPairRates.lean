import HomogeneousRanders.ActualScalarJacobiPairRates

/-! The four metric pairings are genuine ambient quantities.
On each actual chart they agree with the previously derived
local expressions, by exact tangent and covariant registration.
Their differential equations are therefore global. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

theorem actualChartPairAmbientRegistration {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (γ : ℝ → Vec ι)
    (hγ : UnitGeodesic n F γ) (t : ℝ) (ht : γ t∈C.X '' C.U)
    (u w : Vec (Fin n)) :
    let q := C.Y (γ t)
    let v := deriv (fun r => C.Y (γ r)) t
    bilinear (gMatrix (chartEnergy F C) q v) u w=
      fibreHessian F.F (γ t) (deriv γ t) (fderiv ℝ C.X q u) (fderiv ℝ C.X q w) := by
  obtain ⟨hq,_,hv,hvn⟩ := geodesicChartVelocity F C γ hγ t ht
  have hb : C.X (C.Y (γ t))=γ t := C.rightInverse _ ht
  dsimp only
  rw [bilinearSymmetric _ (actualChartMetricSymmetric F C _ _ hq hvn)]
  rw [actualChartBilinearHessian F C _ _ _ _ hq hvn,hb,hv]

theorem actualGlobalJacobiPairRates {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (γ J K : ℝ → Vec ι)
    (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J) (hK : NormalJacobi n F γ K)
    (hAtlas : HasAtlas (ι:=ι) n) (κ : ℝ → ℝ)
    (hκ : ∀ C : SphereChart ι n, ∀ t, γ t∈C.X '' C.U →
       let q := fun r => C.Y (γ r)
       let v := deriv q
       let L := chartEnergy F C
       ∀ u, bilinear (gMatrix L (q t) (v t)) (v t) u=0 →
       matrixAct (curvatureMatrix L (q t) (v t)) u=κ t • u) :
    let D := actualAmbientCovariant F γ J hγ hAtlas
    let E := actualAmbientCovariant F γ K hγ hAtlas
    let M := actualJacobiMetricPair F γ J K
    let A := actualJacobiMetricPair F γ D K
    let B := actualJacobiMetricPair F γ J E
    let Cc := actualJacobiMetricPair F γ D E
    ∀ t, HasDerivAt M (A t+B t) t ∧ HasDerivAt A (Cc t-κ t*M t) t ∧
      HasDerivAt B (Cc t-κ t*M t) t ∧ HasDerivAt Cc (-κ t*(A t+B t)) t := by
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
  obtain ⟨hm,ha,hb,hc⟩ := actualChartCovariantMetricRatesScalar F C γ J K hγ hJ hK
    t ht (κ t) (hκ C t ht)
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
  change HasDerivAt a (c t-κ t*m t) t at ha
  change HasDerivAt b (c t-κ t*m t) t at hb
  change HasDerivAt c (-κ t*(a t+b t)) t at hc
  rw [hea.eq_of_nhds,heb.eq_of_nhds] at hm hc
  rw [hem.eq_of_nhds,hec.eq_of_nhds] at ha hb
  exact ⟨hm.congr_of_eventuallyEq hem.symm,ha.congr_of_eventuallyEq hea.symm,
    hb.congr_of_eventuallyEq heb.symm,hc.congr_of_eventuallyEq hec.symm⟩

end
end HomogeneousRanders
