import HomogeneousRanders.ActualAngularVariationNormality

/-! Complete actual first-variation normal Jacobi field:
initial derivative is the actual angular tangent, the momentum
is zero by the genuine linearized unit-energy identity, and
the original chart spray Jacobi equation holds in every chart.
This supplies the actual angular Jacobi data used by the
common-conjugate-time proof. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators
open Filter Topology Set

theorem actualFamilyPositionVariationVelocity {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (z u : Vec ι×Vec ι)
    (hz : z∈finslerUnitTangentLocus F)
    (c : ℝ→Vec ι×Vec ι) (hc0 : c 0=z) (hc : HasDerivAt c u 0)
    (hcK : ∀ᶠ s in nhds 0,c s∈finslerUnitTangentLocus F) (t : ℝ) :
    HasDerivAt (fun r=>(actualFamilyVariation P z u r).1)
      (actualFamilyVariation P z u t).2 t := by
  let W := actualFamilyVariation P z u
  let d := fun s=>P.flow (c s) t
  have hd := actualFamilyVariationFromCurve P z u c hc0 hc t
  have hd0 : d 0=P.flow z t := by simp [d,hc0]
  have hA := (P.smoothA.differentiable (by simp) _ :
    DifferentiableAt ℝ P.A (P.flow z t)).hasFDerivAt
  rw [←hd0] at hA
  have hAd := hA.comp_hasDerivAt 0 hd
  have hAd1 := (ContinuousLinearMap.fst ℝ (Vec ι) (Vec ι)).hasFDerivAt.comp_hasDerivAt 0 hAd
  have hd2 := (ContinuousLinearMap.snd ℝ (Vec ι) (Vec ι)).hasFDerivAt.comp_hasDerivAt 0 hd
  have he : (fun s=>(P.A (d s)).1)=ᶠ[nhds 0] (fun s=>(d s).2) := by
    filter_upwards [hcK] with s hs
    have hK : d s∈finslerUnitTangentLocus F := by
      by_cases h : s=0
      · rw [h,hd0];exact P.unitInvariant z hz t
      exact P.unitInvariant (c s) hs t
    change (P.A (d s)).1=(d s).2
    rw [←P.registerA hK,intrinsicAmbientFieldFirstComponent F hAtlas _ hK]
  have hEq := (hAd1.congr_of_eventuallyEq he.symm).unique hd2
  have hW := P.variation z u t
  have hh := (ContinuousLinearMap.fst ℝ (Vec ι) (Vec ι)).hasFDerivAt.comp_hasDerivAt t hW
  rw [hd0] at hEq
  erw [hEq] at hh;exact hh

theorem actualAngularVariationMomentumDerivative {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (z u : Vec ι×Vec ι)
    (hz : z∈finslerUnitTangentLocus F)
    (c : ℝ→Vec ι×Vec ι) (hc0 : c 0=z) (hc : HasDerivAt c u 0)
    (hcK : ∀ᶠ s in nhds 0,c s∈finslerUnitTangentLocus F) (t : ℝ) :
    HasDerivAt (fun r=>fderiv ℝ (energy F.F (P.flow z r).1) (P.flow z r).2
      (actualFamilyVariation P z u r).1) 0 t := by
  let γ := fun r=>(P.flow z r).1
  let J := fun r=>(actualFamilyVariation P z u r).1
  have hg := P.geodesic z hz
  have hγ := hg.1
  obtain ⟨C,q₀,hq₀,hx⟩ := hAtlas (γ t) (hγ.2.1 t).1
  have ht : γ t∈C.X '' C.U := ⟨q₀,hq₀,hx⟩
  let q := fun r=>C.Y (γ r)
  let j := fun r=>fderiv ℝ C.Y (γ r) (J r)
  let L := chartEnergy F C
  have hq := geodesicChartVelocity F C γ hγ t ht
  have hEL := actualChartEulerLagrange F C q t hq.1 hq.2.2.2
    (hq.2.1.differentiableAt (by simp)).hasDerivAt
    ((show ContDiffAt ℝ ∞ (deriv q) t from (hq.2.1.fderiv_right (by simp)).clm_apply (contDiffAt_const (c:=(1:ℝ)))).differentiableAt (by simp)).hasDerivAt
    (hγ.2.2 C t ht)
  have hj := actualAngularChartFirstReadout P z u hz c hc0 hc hcK C t ht
  have hj' := hj.differentiableAt.hasDerivAt
  have hinv := actualFamilyChartEnergyVariationZero P z u hz c hc0 hc hcK C t ht
  have h := noetherDerivativeFromActualEL L q (deriv q) j t hEL
    (fun i=> (ContinuousLinearMap.proj i : Vec (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hj') hinv
  obtain ⟨V,hV,himage⟩ := C.relativelyOpen
  have htV : γ t∈V := by rw [himage] at ht;exact ht.1
  have hnear : ∀ᶠ r in nhds t, γ r∈C.X '' C.U := by
    filter_upwards [hγ.1.continuous.continuousAt.eventually (hV.mem_nhds htV)] with r hr
    rw [himage];exact ⟨hr,(hγ.2.1 r).1⟩
  have he : (fun r=>∑ i,dY L (q r) (deriv q r) i*j r i)=ᶠ[nhds t]
    (fun r=>fderiv ℝ (energy F.F (γ r)) (P.flow z r).2 (J r)) := by
    filter_upwards [hnear] with r hr
    have hq' := geodesicChartVelocity F C γ hγ r hr
    have hbase := C.rightInverse _ hr
    have htan := actualFamilyVariationTangent P z u hz c hc0 hc hcK r
    have htan' : Tangent (C.X (q r)) (J r) := by rw [hbase];exact htan
    have hJ := chartDifferentialInverseOnTangent C _ (J r) hq'.1 htan'
    rw [hbase] at hJ
    change fderiv ℝ C.X (q r) (j r)=J r at hJ
    rw [chartMomentumPairingActual F C (q r) (deriv q r) (j r) hq'.1 hq'.2.2.2,
      hbase,hq'.2.2.1,hJ,hg.2 r]
  exact h.congr_of_eventuallyEq he.symm

theorem actualNormalAngularJacobi {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (x y w : Vec ι)
    (hx : OnSphere x) (hy : Tangent x y) (hw : Tangent x w) (hunit : F.F x y=1)
    (horth : fibreHessian F.F x y y w=0) :
    let z := (x,y)
    let γ := fun t=>(P.flow z t).1
    let J := fun t=>(actualFamilyVariation P z ((0:Vec ι),w) t).1
    NormalJacobi n F γ J ∧ J 0=0 ∧ deriv J 0=w ∧
      ∀ t, deriv J t=(actualFamilyVariation P z ((0:Vec ι),w) t).2 := by
  let z := (x,y)
  let u : Vec ι×Vec ι := (0,w)
  let γ := fun t=>(P.flow z t).1
  let J := fun t=>(actualFamilyVariation P z u t).1
  let c := fun s=>(x,actualAngularCurve F x y w s)
  have hz : z∈finslerUnitTangentLocus F := ⟨hx,hy,hunit⟩
  obtain ⟨hc0,hcD,hcK⟩ := actualAngularCurveSpec F x y w hx hy hw hunit horth
  have hc0' : c 0=z := by simp [c,z,hc0]
  have hcD' : HasDerivAt c u 0 := (hasDerivAt_const (0:ℝ) x).prodMk hcD
  have hJ0 : J 0=0 := by
    unfold J
    rw [actualFamilyVariationInitial]
  have hJd : ∀ t, HasDerivAt J (actualFamilyVariation P z u t).2 t :=
    actualFamilyPositionVariationVelocity P z u hz c hc0' hcD' hcK
  have hJd0 : deriv J 0=w := by rw [(hJd 0).deriv,actualFamilyVariationInitial]
  let m := fun r=>fderiv ℝ (energy F.F (P.flow z r).1) (P.flow z r).2 (J r)
  have hm := actualAngularVariationMomentumDerivative P z u hz c hc0' hcD' hcK
  have hm0 : m 0=0 := by unfold m;rw [hJ0,map_zero]
  have hmc : ∀ t,m t=0 := by
    intro t
    rw [←hm0]
    exact is_const_of_deriv_eq_zero (fun r=>(hm r).differentiableAt) (fun r=>(hm r).deriv) t 0
  have hγ := P.geodesic z hz
  refine ⟨⟨contDiff_fst.comp (actualFamilyVariationSmooth P z u),?_,?_⟩,
    hJ0,hJd0,fun t=>(hJd t).deriv⟩
  · intro t
    have ht := actualFamilyVariationTangent P z u hz c hc0' hcD' hcK t
    refine ⟨ht,?_⟩
    obtain ⟨hxt,hyt,hF⟩ := hγ.1.2.1 t
    have hyn : deriv γ t≠0 := by intro h;rw [h,F.zero _ hxt] at hF;norm_num at hF
    rw [energyHessianEulerActual F _ _ _ hxt hyt ht hyn,hγ.2 t]
    exact hmc t
  · exact actualAngularVariationChartJacobi P z u hz c hc0' hcD' hcK

end
end HomogeneousRanders
