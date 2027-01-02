import HomogeneousRanders.ActualParallelAmbientCoefficient
import HomogeneousRanders.ODEFlowC1Dependence

/-! The true parallel coefficient along a genuine finite-window
geodesic is continuous as an ambient linear operator. The chart
chosen at a given state is immaterial by overlap; local smooth
spray derivatives give continuity. This yields actual ambient
linear ODE solutions, before establishing their tangent and
metric-parallel properties. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped BigOperators ContDiff

theorem chartParallelCoefficientProductRead {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (x y u : Vec ι)
    (hz : (x,y)∈finslerUnitTangentLocus F) (hC : x∈C.X '' C.U) :
    chartParallelAmbientCoefficient F C x y u=
      (1/2:ℝ) • (fderiv ℝ (chartAmbientSprayExtension F C) (x,y)
        (0,tangentProjection x u)).2 := by
  let h := fun v : Vec ι=>(x,v)
  have hd : HasFDerivAt h ((ContinuousLinearMap.inr ℝ (Vec ι) (Vec ι))) y := by
    simpa using (hasFDerivAt_const (𝕜:=ℝ) x y).prodMk (hasFDerivAt_id y)
  have hs := (chartAmbientSprayExtensionSmooth F C (x,y) hz hC).differentiableAt (by simp)
  have hh := hs.hasFDerivAt.comp y hd
  have h₂ := hh.snd
  have he := congrArg (fun L=>L (tangentProjection x u)) h₂.fderiv
  change fderiv ℝ (chartAmbientVelocityAcceleration F C x) y (tangentProjection x u)=
    (fderiv ℝ (chartAmbientSprayExtension F C) (x,y) (0,tangentProjection x u)).2 at he
  unfold chartParallelAmbientCoefficient
  rw [he]

theorem chartParallelCoefficientSmoothAlong {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (γ : ℝ→Vec ι)
    (hγ : UnitGeodesic n F γ) (t : ℝ) (hC : γ t∈C.X '' C.U) (u : Vec ι) :
    ContDiffAt ℝ ∞ (fun r=>chartParallelAmbientCoefficient F C (γ r) (deriv γ r) u) t := by
  let z := fun r=>(γ r,deriv γ r)
  have hZ : ContDiffAt ℝ ∞ z t :=
    hγ.1.contDiffAt.prodMk ((hγ.1.contDiffAt.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ))))
  have hU : ContDiffAt ℝ ∞ (fun r=>tangentProjection (γ r) u) t := by
    have he : (fun r=>tangentProjection (γ r) u)=(fun r=>u-dot (γ r) u • γ r) :=
      funext (fun r=>normalProjectionFormula _ _ (hγ.2.1 r).1)
    rw [he]
    unfold dot
    have hγs : ContDiffAt ℝ ∞ γ t := hγ.1.contDiffAt
    exact contDiffAt_const.sub ((ContDiffAt.sum (s := Finset.univ) (fun i _ => ((contDiffAt_pi.mp hγs) i).mul (contDiffAt_const (c := u i)))).smul hγs)
  have hs := (chartAmbientSprayExtensionSmooth F C (z t) (hγ.2.1 t) hC).fderiv_right (m := ∞) (by simp)
  have hh : ContDiffAt ℝ ∞ (fun r=>
      (1/2:ℝ) • (fderiv ℝ (chartAmbientSprayExtension F C) (z r)
        (0,tangentProjection (γ r) u)).2) t :=
    (((hs.comp t hZ).clm_apply (contDiffAt_const.prodMk hU)).snd).const_smul _
  obtain ⟨U,hUopen,himage⟩ := C.relativelyOpen
  have ht : γ t∈U := by rw [himage] at hC;exact hC.1
  have hnear : ∀ᶠ r in nhds t, γ r∈C.X '' C.U := by
    filter_upwards [hγ.1.continuous.continuousAt.eventually (hUopen.mem_nhds ht)] with r hr
    rw [himage];exact ⟨hr,(hγ.2.1 r).1⟩
  have he : (fun r=>chartParallelAmbientCoefficient F C (γ r) (deriv γ r) u)=ᶠ[nhds t]
      (fun r=>(1/2:ℝ) • (fderiv ℝ (chartAmbientSprayExtension F C) (z r)
        (0,tangentProjection (γ r) u)).2) := by
    filter_upwards [hnear] with r hr
    exact chartParallelCoefficientProductRead F C (γ r) (deriv γ r) u (hγ.2.1 r) hr
  exact hh.congr_of_eventuallyEq he

def actualParallelCoefficientAlong {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (γ : ℝ→Vec ι) (hγ : UnitGeodesic n F γ)
    (hAtlas : HasAtlas (ι:=ι) n) (t : ℝ) (u : Vec ι) : Vec ι :=
  chartParallelAmbientCoefficient F (actualCurveChosenChart hAtlas γ (fun r=>(hγ.2.1 r).1) t)
    (γ t) (deriv γ t) u

theorem actualParallelCoefficientRegistration {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (γ : ℝ→Vec ι) (hγ : UnitGeodesic n F γ)
    (hAtlas : HasAtlas (ι:=ι) n) (C : SphereChart ι n)
    (t : ℝ) (u : Vec ι) (hC : γ t∈C.X '' C.U) :
    actualParallelCoefficientAlong F γ hγ hAtlas t u=
      chartParallelAmbientCoefficient F C (γ t) (deriv γ t) u :=
  chartParallelAmbientCoefficientOverlap F _ C (γ t) (deriv γ t) u (hγ.2.1 t)
    (actualCurveChosenChartMember hAtlas γ _ t) hC

theorem actualParallelCoefficientContinuous {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (γ : ℝ→Vec ι) (hγ : UnitGeodesic n F γ)
    (hAtlas : HasAtlas (ι:=ι) n) (u : Vec ι) :
    Continuous (fun t=>actualParallelCoefficientAlong F γ hγ hAtlas t u) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let C := actualCurveChosenChart hAtlas γ (fun r=>(hγ.2.1 r).1) t
  have hC := actualCurveChosenChartMember hAtlas γ (fun r=>(hγ.2.1 r).1) t
  have hC' := (chartParallelCoefficientSmoothAlong F C γ hγ t hC u).continuousAt
  obtain ⟨U,hU,himage⟩ := C.relativelyOpen
  have ht : γ t∈U := by rw [himage] at hC;exact hC.1
  have he : (fun r=>actualParallelCoefficientAlong F γ hγ hAtlas r u)=ᶠ[nhds t]
      (fun r=>chartParallelAmbientCoefficient F C (γ r) (deriv γ r) u) := by
    filter_upwards [hγ.1.continuous.continuousAt.eventually (hU.mem_nhds ht)] with r hr
    exact actualParallelCoefficientRegistration F γ hγ hAtlas C r u (by rw [himage];exact ⟨hr,(hγ.2.1 r).1⟩)
  exact hC'.congr_of_eventuallyEq he

def actualParallelCoefficientCLM {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (γ : ℝ→Vec (Fin (n+1))) (hγ : UnitGeodesic n F γ)
    (hAtlas : HasAtlas (ι:=Fin (n+1)) n) (t : ℝ) :
    Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1)) :=
  ∑ i,∑ j,actualParallelCoefficientAlong F γ hγ hAtlas t (localBasis j) i •
    ((ContinuousLinearMap.proj j : Vec (Fin (n+1))→L[ℝ]ℝ).smulRight (localBasis i))

theorem actualParallelCoefficientCLMApply {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (γ : ℝ→Vec (Fin (n+1))) (hγ : UnitGeodesic n F γ)
    (hAtlas : HasAtlas (ι:=Fin (n+1)) n) (t : ℝ) (u : Vec (Fin (n+1))) :
    actualParallelCoefficientCLM F γ hγ hAtlas t u=actualParallelCoefficientAlong F γ hγ hAtlas t u := by
  let C := actualCurveChosenChart hAtlas γ (fun r=>(hγ.2.1 r).1) t
  have hC := actualCurveChosenChartMember hAtlas γ (fun r=>(hγ.2.1 r).1) t
  let x := γ t
  let y := deriv γ t
  let L := fderiv ℝ (chartAmbientVelocityAcceleration F C x) y
  let P := tangentProjectionLinear x (hγ.2.1 t).1
  let K : Vec (Fin (n+1))→ₗ[ℝ]Vec (Fin (n+1)) :=
    (1/2:ℝ) • (L.toLinearMap.comp ((tangentSubmodule x).subtype.comp P))
  have hK : ∀ w,K w=actualParallelCoefficientAlong F γ hγ hAtlas t w := by
    intro w
    rw [actualParallelCoefficientRegistration F γ hγ hAtlas C t w hC]
    rfl
  have hu : ∑ j,u j • localBasis j=u := by
    funext i
    simp [localBasis,Pi.smul_apply,smul_eq_mul]
  have hh := congrArg K hu
  rw [map_sum] at hh
  simp_rw [map_smul,hK] at hh
  rw [←hh]
  funext i
  unfold actualParallelCoefficientCLM
  simp [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,localBasis,Pi.smul_apply,smul_eq_mul,mul_ite]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem actualParallelCoefficientCLMContinuous {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (γ : ℝ→Vec (Fin (n+1))) (hγ : UnitGeodesic n F γ)
    (hAtlas : HasAtlas (ι:=Fin (n+1)) n) :
    Continuous (actualParallelCoefficientCLM F γ hγ hAtlas) := by
  unfold actualParallelCoefficientCLM
  exact continuous_finset_sum _ (fun i _=>continuous_finset_sum _ (fun j _=>
    ((continuous_apply i).comp (actualParallelCoefficientContinuous F γ hγ hAtlas (localBasis j))).smul continuous_const))

theorem actualParallelAmbientSolution {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (γ : ℝ→Vec (Fin (n+1))) (hγ : UnitGeodesic n F γ)
    (hAtlas : HasAtlas (ι:=Fin (n+1)) n) (T : ℝ) (hT : 0≤T)
    (u : Vec (Fin (n+1))) :
    ∃ W : ℝ→Vec (Fin (n+1)),W 0=u ∧
      ∀ t∈Icc 0 T,HasDerivAt W (actualParallelCoefficientAlong F γ hγ hAtlas t (W t)) t := by
  obtain ⟨W,hW0,hWd⟩ := actualLinearODEOnFiniteWindow (actualParallelCoefficientCLM F γ hγ hAtlas)
    T hT (actualParallelCoefficientCLMContinuous F γ hγ hAtlas).continuousOn u
  refine ⟨W,hW0,?_⟩
  intro t ht
  simpa only [actualParallelCoefficientCLMApply] using hWd t ht

end
end HomogeneousRanders
