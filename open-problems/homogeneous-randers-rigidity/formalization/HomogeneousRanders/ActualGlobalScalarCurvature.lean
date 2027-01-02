import HomogeneousRanders.ActualCrossChartCurvatureRegistration
import HomogeneousRanders.LocalScalarCurvatureFunction

/-! The scalar curvature along a genuine geodesic with a
nowhere-zero normal Jacobi field is a single smooth function.
The chosen chart is permitted to vary with time; its scalar
is proven independent on overlaps, so smoothness follows
from a fixed actual chart around each time. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

def actualChartCurvatureAlongField {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (γ J : ℝ → Vec ι) (t : ℝ) : ℝ :=
  normalCurvatureCoefficient (chartEnergy F C) (C.Y (γ t))
    (deriv (fun r => C.Y (γ r)) t) (fderiv ℝ C.Y (γ t) (J t))

theorem actualChartCurvatureAlongFieldSpec {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (γ J : ℝ → Vec ι) (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J)
    (hflag : ScalarFlag n F) (t : ℝ) (ht : γ t∈C.X '' C.U) (hJt : J t≠0) :
    let q := fun r => C.Y (γ r)
    let v := deriv q
    let L := chartEnergy F C
    ∀ u, bilinear (gMatrix L (q t) (v t)) (v t) u=0 →
      matrixAct (curvatureMatrix L (q t) (v t)) u=
        actualChartCurvatureAlongField F C γ J t • u := by
  let q := fun r => C.Y (γ r)
  let v := deriv q
  let L := chartEnergy F C
  let j := fderiv ℝ C.Y (γ t) (J t)
  obtain ⟨hqt,hqs,_,hvt⟩ := geodesicChartVelocity F C γ hγ t ht
  have hq : HasDerivAt q (v t) t := (hqs.differentiableAt (by simp)).hasDerivAt
  have hv : HasDerivAt v ((-2:ℝ) • spray L (q t) (v t)) t := by
    have hd : ContDiffAt ℝ ∞ v t := (hqs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
    have he : deriv v t = (-2:ℝ) • spray L (q t) (v t) := hγ.2.2 C t ht
    rw [←he]
    exact (hd.differentiableAt (by simp)).hasDerivAt
  obtain ⟨a,ha⟩ := actualScalarNormalOperatorAlongGeodesic F C q v t hqt hvt hq hv
    (Or.inr (hflag.2 C (q t) (v t) hqt hvt))
  have hjn : j≠0 := by
    intro h
    have he := chartJacobiLiftActual F C γ J hJ t ht
    change fderiv ℝ C.X (q t) j=J t at he
    rw [h,map_zero] at he
    exact hJt he.symm
  have hj := actualChartJacobiNormal F C γ J hγ hJ t ht
  have hR := ha j hj
  have hp := actualChartMatrixPositive F C (q t) (v t) j hqt hvt hjn
  have he : actualChartCurvatureAlongField F C γ J t=a := by
    change bilinear (gMatrix L (q t) (v t)) (matrixAct (curvatureMatrix L (q t) (v t)) j) j/
      bilinear (gMatrix L (q t) (v t)) j j=a
    rw [hR,bilinearSmulFirst]
    exact mul_div_cancel_right₀ _ (ne_of_gt hp)
  dsimp only
  intro u hu
  rw [he]
  exact ha u hu

theorem actualChartCurvatureAlongFieldSmooth {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (γ J : ℝ → Vec ι) (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J)
    (t : ℝ) (ht : γ t∈C.X '' C.U) (hJt : J t≠0) :
    ContDiffAt ℝ ∞ (actualChartCurvatureAlongField F C γ J) t := by
  let q := fun r => C.Y (γ r)
  let v := deriv q
  let j := fun r => fderiv ℝ C.Y (γ r) (J r)
  obtain ⟨hqt,hqs,_,hvt⟩ := geodesicChartVelocity F C γ hγ t ht
  have hvS : ContDiffAt ℝ ∞ v t := (hqs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  have hjS : ContDiffAt ℝ ∞ j t := actualChartJacobiSmooth F C γ J hγ hJ t ht
  have hj0 : j t≠0 := by
    intro h
    have he := chartJacobiLiftActual F C γ J hJ t ht
    change fderiv ℝ C.X (q t) (j t)=J t at he
    rw [h,map_zero] at he
    exact hJt he.symm
  exact (localNormalCurvatureSmooth F C (q t) (v t) (j t) hqt hvt hj0).comp t
    ((hqs.prodMk hvS).prodMk hjS)

theorem actualChartCurvatureAlongFieldEq {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C D : SphereChart ι n)
    (γ J : ℝ → Vec ι) (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J)
    (hflag : ScalarFlag n F) (t : ℝ) (hC : γ t∈C.X '' C.U) (hD : γ t∈D.X '' D.U)
    (hJt : J t≠0) :
    actualChartCurvatureAlongField F C γ J t=actualChartCurvatureAlongField F D γ J t := by
  have hc := actualChartCurvatureAlongFieldSpec F C γ J hγ hJ hflag t hC hJt
    _ (actualChartJacobiNormal F C γ J hγ hJ t hC)
  have hd := actualChartCurvatureAlongFieldSpec F D γ J hγ hJ hflag t hD hJt
    _ (actualChartJacobiNormal F D γ J hγ hJ t hD)
  exact actualScalarCurvatureChartIndependentOnField F C D γ J hγ hJ t hC hD hJt _ _ hc hd

def actualCurveChosenChart {ι : Type*} [Fintype ι] {n : ℕ}
    (hAtlas : HasAtlas (ι:=ι) n) (γ : ℝ → Vec ι) (hs : ∀ t, OnSphere (γ t)) (t : ℝ) :
    SphereChart ι n := Classical.choose (hAtlas _ (hs t))

theorem actualCurveChosenChartMember {ι : Type*} [Fintype ι] {n : ℕ}
    (hAtlas : HasAtlas (ι:=ι) n) (γ : ℝ → Vec ι) (hs : ∀ t, OnSphere (γ t)) (t : ℝ) :
    γ t∈(actualCurveChosenChart hAtlas γ hs t).X '' (actualCurveChosenChart hAtlas γ hs t).U := by
  obtain ⟨q,hq,he⟩ := Classical.choose_spec (hAtlas _ (hs t))
  exact ⟨q,hq,he⟩

def actualGlobalScalarAlongField {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (γ J : ℝ → Vec ι) (hγ : UnitGeodesic n F γ)
    (hflag : ScalarFlag n F) (t : ℝ) : ℝ :=
  actualChartCurvatureAlongField F
    (actualCurveChosenChart hflag.1 γ (fun r => (hγ.2.1 r).1) t) γ J t

theorem actualGlobalScalarAlongFieldSpec {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (γ J : ℝ → Vec ι)
    (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J)
    (hflag : ScalarFlag n F) (t : ℝ) (ht : γ t∈C.X '' C.U) (hJt : J t≠0) :
    actualGlobalScalarAlongField F γ J hγ hflag t=actualChartCurvatureAlongField F C γ J t := by
  unfold actualGlobalScalarAlongField
  exact actualChartCurvatureAlongFieldEq F _ C γ J hγ hJ hflag t
    (actualCurveChosenChartMember hflag.1 γ _ t) ht hJt

theorem actualGlobalScalarAlongFieldSmooth {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (γ J : ℝ → Vec ι) (hγ : UnitGeodesic n F γ)
    (hJ : NormalJacobi n F γ J) (hflag : ScalarFlag n F) (hne : ∀ t, J t≠0) :
    ContDiff ℝ ∞ (actualGlobalScalarAlongField F γ J hγ hflag) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  let C := actualCurveChosenChart hflag.1 γ (fun r => (hγ.2.1 r).1) t
  have ht := actualCurveChosenChartMember hflag.1 γ (fun r => (hγ.2.1 r).1) t
  have hC := actualChartCurvatureAlongFieldSmooth F C γ J hγ hJ t ht (hne t)
  obtain ⟨U,hU,hCU⟩ := C.relativelyOpen
  have hUt : γ t∈U := by rw [hCU] at ht;exact ht.1
  have he : actualChartCurvatureAlongField F C γ J=ᶠ[nhds t]
      actualGlobalScalarAlongField F γ J hγ hflag := by
    filter_upwards [hγ.1.continuous.continuousAt.eventually (hU.mem_nhds hUt)] with r hr
    have hr' : γ r∈C.X '' C.U := by rw [hCU];exact ⟨hr,(hγ.2.1 r).1⟩
    exact (actualGlobalScalarAlongFieldSpec F C γ J hγ hJ hflag r hr' (hne r)).symm
  exact hC.congr_of_eventuallyEq he.symm

end
end HomogeneousRanders
