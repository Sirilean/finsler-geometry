import HomogeneousRanders.ActualScalarPhaseTrace
import HomogeneousRanders.ActualSmoothCompactExtension

/-! Construct one global smooth scalar coefficient on ambient phase
space by gluing the actual normal trace on the compact unit locus.
The value is proved to register with each actual geodesic at every time. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set
open scoped Classical

def actualUnitPhaseScalar {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hflag : ScalarFlag n F) (hn : 2≤n)
    (P : ActualUnitFlowFamily F hflag.1) (z : Vec ι×Vec ι) : ℝ :=
  if hz : z∈finslerUnitTangentLocus F then
    actualGlobalScalarGeneral F hflag hn (fun t=>(P.flow z t).1) (P.geodesic z hz).1 0
  else 0

theorem actualUnitPhaseScalarChart {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hflag : ScalarFlag n F) (hn : 2≤n)
    (P : ActualUnitFlowFamily F hflag.1) (z : Vec ι×Vec ι)
    (hz : z∈finslerUnitTangentLocus F) (C : SphereChart ι n)
    (hC : z.1∈C.X '' C.U) :
    actualUnitPhaseScalar F hflag hn P z=actualChartScalarTrace F C z := by
  let γ := fun t=>(P.flow z t).1
  have hγ := (P.geodesic z hz).1
  have h0 : γ 0=z.1 := by unfold γ;rw [P.initial]
  have hd : deriv γ 0=z.2 := by rw [(P.geodesic z hz).2 0,P.initial]
  have hc : γ 0∈C.X '' C.U := by rwa [h0]
  have h := actualChartScalarTraceAtGeodesic F hflag hn C γ hγ 0 hc
  unfold actualUnitPhaseScalar
  rw [dif_pos hz]
  rw [h0,hd] at h
  exact h.symm

theorem actualSmoothUnitScalarExtension {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hflag : ScalarFlag n F) (hn : 2≤n)
    (P : ActualUnitFlowFamily F hflag.1) :
    ∃ K : Vec ι×Vec ι→ℝ, ContDiff ℝ ∞ K ∧ HasCompactSupport K ∧
      ∀ z (hz : z∈finslerUnitTangentLocus F),∀ t,
        K (P.flow z t)=actualGlobalScalarGeneral F hflag hn
          (fun r=>(P.flow z r).1) (P.geodesic z hz).1 t := by
  have hl : ∀ z∈finslerUnitTangentLocus F,∃ A : Vec ι×Vec ι→ℝ,
      ∀ᶠ y in nhds z, ContDiffAt ℝ ∞ A y ∧
        (y∈finslerUnitTangentLocus F → actualUnitPhaseScalar F hflag hn P y=A y) := by
    intro z hz
    obtain ⟨C,q,hq,hx⟩ := hflag.1 z.1 hz.1
    refine ⟨actualChartScalarTrace F C,?_⟩
    filter_upwards [chartScalarOpenLocal F C z hz ⟨q,hq,hx⟩] with y hy
    exact ⟨hy.1, fun hY => actualUnitPhaseScalarChart F hflag hn P y hY C (hy.2 hY)⟩
  obtain ⟨K,hK,hcompact,hEq⟩ := smoothCompactExtensionOfOpenLocal
    (finslerUnitTangentLocus F) (actualFinslerUnitTangentCompact F)
    (actualUnitPhaseScalar F hflag hn P) hl
  refine ⟨K,hK,hcompact,?_⟩
  intro z hz t
  let γ := fun r=>(P.flow z r).1
  have hγ := (P.geodesic z hz).1
  let C := actualCurveChosenChart hflag.1 γ (fun s=>(hγ.2.1 s).1) t
  have hc := actualCurveChosenChartMember hflag.1 γ (fun s=>(hγ.2.1 s).1) t
  have hd := (P.geodesic z hz).2 t
  have h := actualChartScalarTraceAtGeodesic F hflag hn C γ hγ t hc
  change deriv γ t=(P.flow z t).2 at hd
  rw [hd] at h
  rw [←hEq (P.unitInvariant z hz t),
    actualUnitPhaseScalarChart F hflag hn P (P.flow z t) (P.unitInvariant z hz t) C hc]
  exact h

end
end HomogeneousRanders
