import HomogeneousRanders.AbstractActualRoundPulledSphereChart
import HomogeneousRanders.AbstractActualScalarCurvatureSmooth
import HomogeneousRanders.ActualRicciAllChartInvariant

/-! All-chart flag transport for the actual transferred sphere metric.
We compare genuine unit geodesics and normal Jacobi fields, then
use the actual degree-two curvature and degree-zero fibre Hessian
to remove the unit normalization. Thus the original all-chart
flag condition, not just a selected atlas, is transferred. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff

theorem actualFlagPositiveVelocityScaleIff {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (C : SphereChart (Fin (n+1)) n)
    (q v : Vec (Fin n)) (hq : q∈C.U) (hv : v≠0) (a : ℝ) (ha : 0<a) (κ : ℝ) :
    FlagEquation (chartEnergy F C) q (a • v) κ ↔ FlagEquation (chartEnergy F C) q v κ := by
  have hG := chartGScale F C q v hq hv a ha
  have hR := actualNavigationCurvatureVelocityScale F C q v hq hv a ha
  have hL := chartEnergyScale F C q v hq a ha
  have ha2 : a^2≠0 := pow_ne_zero _ ha.ne'
  unfold FlagEquation
  rw [hG,hR,hL]
  constructor
  · intro h u hu
    have hu' : bilinear (gMatrix (chartEnergy F C) q v) (a • v) u=0 := by
      rw [bilinearSmulFirst,hu,mul_zero]
    have he := h u hu'
    rw [matrixActSmulActual,bilinearSmulFirst] at he
    apply mul_left_cancel₀ ha2
    calc
      a^2 * bilinear (gMatrix (chartEnergy F C) q v)
        (matrixAct (curvatureMatrix (chartEnergy F C) q v) u) u
          = κ * (2 * (a^2 * chartEnergy F C q v)) *
              bilinear (gMatrix (chartEnergy F C) q v) u u := he
      _ = a^2*(κ*(2*chartEnergy F C q v)*bilinear (gMatrix (chartEnergy F C) q v) u u) := by ring
  · intro h u hu
    rw [bilinearSmulFirst] at hu
    have hz := (mul_eq_zero.mp hu).resolve_left ha.ne'
    rw [matrixActSmulActual,bilinearSmulFirst,h u hz]
    ring

theorem actualUnitFlagAtChartsIff {n : ℕ} (F : SphereMetric (Fin (n+1)))
    (x y : Vec (Fin (n+1))) (hx : OnSphere x) (hy : Tangent x y) (hunit : F.F x y=1)
    (C D : SphereChart (Fin (n+1)) n) (q v r w : Vec (Fin n))
    (hq : q∈C.U) (hr : r∈D.U) (hC : C.X q=x) (hD : D.X r=x)
    (hv : fderiv ℝ C.X q v=y) (hw : fderiv ℝ D.X r w=y) (κ : ℝ) :
    FlagEquation (chartEnergy F C) q v κ ↔ FlagEquation (chartEnergy F D) r w κ := by
  have hOne (C D : SphereChart (Fin (n+1)) n) (q v r w : Vec (Fin n))
      (hq : q∈C.U) (hr : r∈D.U) (hC : C.X q=x) (hD : D.X r=x)
      (hv : fderiv ℝ C.X q v=y) (hw : fderiv ℝ D.X r w=y) :
      FlagEquation (chartEnergy F C) q v κ → FlagEquation (chartEnergy F D) r w κ := by
    intro hK z hz
    have hv0 : v≠0 := by
      intro h;rw [h,map_zero] at hv
      rw [←hv,F.zero x hx] at hunit;norm_num at hunit
    have hw0 : w≠0 := by
      intro h;rw [h,map_zero] at hw
      rw [←hw,F.zero x hx] at hunit;norm_num at hunit
    let a := fderiv ℝ D.X r z
    have ha : Tangent x a := hD ▸ D.tangentImage r hr z
    have hN : fibreHessian F.F x y y a=0 := by
      have h := actualChartBilinearHessian F D r w w z hr hw0
      rw [hD,hw,show fderiv ℝ D.X r z=a from rfl] at h
      rw [←h,bilinearSymmetric _ (actualChartMetricSymmetric F D r w hr hw0)]
      exact hz
    obtain ⟨u,hu,_⟩ := C.tangentBijective q hq a (by rwa [hC])
    have huN : bilinear (gMatrix (chartEnergy F C) q v) v u=0 := by
      rw [bilinearSymmetric _ (actualChartMetricSymmetric F C q v hq hv0),
        actualChartBilinearHessian F C q v v u hq hv0,hC,hv,hu]
      exact hN
    have hp := hK u huN
    have hmetric : bilinear (gMatrix (chartEnergy F C) q v) u u=
        bilinear (gMatrix (chartEnergy F D) r w) z z := by
      rw [actualChartBilinearHessian F C q v u u hq hv0,
        actualChartBilinearHessian F D r w z z hr hw0,hC,hD,hv,hw,hu]
    have hE : chartEnergy F C q v=chartEnergy F D r w := by
      unfold chartEnergy;rw [hC,hD,hv,hw]
    obtain ⟨γ,hγ,hγ0,hγd⟩ := actualGlobalUnitGeodesic F (actualRoundSphereAtlas n) x y hx hy hunit
    have hct : γ 0∈C.X '' C.U := ⟨q,hq,hC.trans hγ0.symm⟩
    have hdt : γ 0∈D.X '' D.U := ⟨r,hr,hD.trans hγ0.symm⟩
    have hq0 : C.Y (γ 0)=q := by rw [hγ0,←hC,C.leftInverse q hq]
    have hr0 : D.Y (γ 0)=r := by rw [hγ0,←hD,D.leftInverse r hr]
    have hqv := (geodesicChartVelocity F C γ hγ 0 hct).2.2.1
    have hrv := (geodesicChartVelocity F D γ hγ 0 hdt).2.2.1
    change fderiv ℝ C.X (C.Y (γ 0)) (deriv (fun t=>C.Y (γ t)) 0)=deriv γ 0 at hqv
    change fderiv ℝ D.X (D.Y (γ 0)) (deriv (fun t=>D.Y (γ t)) 0)=deriv γ 0 at hrv
    rw [hq0,hγd] at hqv
    rw [hr0,hγd] at hrv
    have hv' : deriv (fun t=>C.Y (γ t)) 0=v :=
      chartTangentInjective C q hq (hqv.trans hv.symm)
    have hw' : deriv (fun t=>D.Y (γ t)) 0=w :=
      chartTangentInjective D r hr (hrv.trans hw.symm)
    have hju : fderiv ℝ C.Y (γ 0) a=u := by
      rw [hγ0,←hC,←hu,chartDifferentialLeftInverse C q u hq]
    have hjz : fderiv ℝ D.Y (γ 0) a=z := by
      rw [hγ0,←hD,show a=fderiv ℝ D.X r z from rfl,chartDifferentialLeftInverse D r z hr]
    have hR := actualNormalCurvatureQuadraticChartInvariant F (actualRoundSphereAtlas n) γ hγ C D hct hdt a
      (by rwa [hγ0]) (by rwa [hγ0,hγd])
    dsimp only at hR
    rw [hq0,hr0,hv',hw',hju,hjz] at hR
    rw [←hR,hp,hE,hmetric]
  exact ⟨hOne C D q v r w hq hr hC hD hv hw,hOne D C r w q v hr hq hD hC hw hv⟩

theorem actualFlagAtChartsIff {n : ℕ} (F : SphereMetric (Fin (n+1)))
    (C D : SphereChart (Fin (n+1)) n) (q v r w : Vec (Fin n))
    (hq : q∈C.U) (hr : r∈D.U) (hv0 : v≠0)
    (hx : C.X q=D.X r) (hy : fderiv ℝ C.X q v=fderiv ℝ D.X r w) (κ : ℝ) :
    FlagEquation (chartEnergy F C) q v κ ↔ FlagEquation (chartEnergy F D) r w κ := by
  let x := C.X q
  let y := fderiv ℝ C.X q v
  let a := F.F x y
  have ha : 0<a := F.positive x y (C.sphereImage q hq) (C.tangentImage q hq v)
    (chartTangentNonzero C q v hq hv0)
  have hw0 : w≠0 := by
    intro he;rw [he,map_zero] at hy
    exact chartTangentNonzero C q v hq hv0 hy
  let b := a⁻¹
  have hb : 0<b := inv_pos.mpr ha
  let z := b • y
  have hunit : F.F x z=1 := by
    unfold z b
    rw [F.posHomogeneous x y _ (C.sphereImage q hq) (C.tangentImage q hq v) hb,
      inv_mul_cancel₀ ha.ne']
  have he : fderiv ℝ C.X q (b • v)=z := by simp [z,y]
  have hf : fderiv ℝ D.X r (b • w)=z := by simp [z,y,hy]
  have hz : Tangent x z := by rw [←he];exact C.tangentImage q hq _
  exact (actualFlagPositiveVelocityScaleIff F C q v hq hv0 b hb κ).symm.trans
    ((actualUnitFlagAtChartsIff F x z (C.sphereImage q hq) hz hunit C D q (b • v) r (b • w)
      hq hr rfl hx.symm he hf κ).trans
      (actualFlagPositiveVelocityScaleIff F D r w hr hw0 b hb κ))

universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I) (D : AbstractRoundAtlasDiffeomorphism A)

theorem abstractActualRoundConstantFlag (κ : ℝ) (hK : AbstractAtlasConstantFlag A κ) :
    ConstantFlag n (abstractActualRoundSphereMetric A D) κ := by
  refine ⟨actualRoundSphereAtlas n,?_⟩
  intro C q v hq hv
  let x : RoundSphereType n := ⟨C.X q,C.sphereImage q hq⟩
  obtain ⟨i,s,hs,r,hr,hx⟩ := abstractRoundPulledChartCover A D x
  let E := abstractRoundPulledSphereChart A D i s hs
  obtain ⟨w,hw,_⟩ := E.tangentBijective r hr (fderiv ℝ C.X q v)
    (by rw [hx];exact C.tangentImage q hq v)
  have hw0 : w≠0 := by
    intro e;rw [e,map_zero] at hw;exact chartTangentNonzero C q v hq hv hw.symm
  exact (actualFlagAtChartsIff _ C E q v r w hq hr hv hx.symm hw.symm κ).2
    ((abstractRoundPulledChartFlag A D i s hs r w hr κ).2 (hK i r w hr.1 hw0))

theorem abstractActualRoundScalarFlag (hK : AbstractAtlasScalarFlag A) :
    ScalarFlag n (abstractActualRoundSphereMetric A D) := by
  refine ⟨actualRoundSphereAtlas n,?_⟩
  intro C q v hq hv
  let x : RoundSphereType n := ⟨C.X q,C.sphereImage q hq⟩
  obtain ⟨i,s,hs,r,hr,hx⟩ := abstractRoundPulledChartCover A D x
  let E := abstractRoundPulledSphereChart A D i s hs
  obtain ⟨w,hw,_⟩ := E.tangentBijective r hr (fderiv ℝ C.X q v)
    (by rw [hx];exact C.tangentImage q hq v)
  have hw0 : w≠0 := by
    intro e;rw [e,map_zero] at hw;exact chartTangentNonzero C q v hq hv hw.symm
  obtain ⟨κ,h⟩ := hK i r w hr.1 hw0
  exact ⟨κ,(actualFlagAtChartsIff _ C E q v r w hq hr hv hx.symm hw.symm κ).2
    ((abstractRoundPulledChartFlag A D i s hs r w hr κ).2 h)⟩

end
end HomogeneousRanders
