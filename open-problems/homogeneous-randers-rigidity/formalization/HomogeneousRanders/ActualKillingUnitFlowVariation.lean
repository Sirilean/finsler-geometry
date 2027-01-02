import HomogeneousRanders.ActualKillingJointSmooth
import HomogeneousRanders.ActualCommonFirstTimeGoal

/-! An actual Killing orbit of a geodesic is exactly the actual
complete unit flow of its transformed initial state. Genuine joint
smoothness supplies a differentiable transformed initial curve.
This gives both Noether and the Jacobi equation from the already
proved full geometric variation theorem, without new assumptions. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped ContDiff

def actualKillingInitialCurve {n : ℕ} {F : SphereMetric (Fin (n+1))}
    (X : KillingVariation F) (γ : ℝ→Vec (Fin (n+1))) (s : ℝ) :
    Vec (Fin (n+1))×Vec (Fin (n+1)) :=
  ((X.flow s).f (γ 0),deriv (fun t=>(X.flow s).f (γ t)) 0)

theorem actualKillingInitialCurveUnit {n : ℕ} {F : SphereMetric (Fin (n+1))}
    (X : KillingVariation F) (γ : ℝ→Vec (Fin (n+1))) (hγ : UnitGeodesic n F γ) (s : ℝ) :
    actualKillingInitialCurve X γ s∈finslerUnitTangentLocus F :=
  (actualArbitraryIsometryUnitGeodesic F (X.flow s) (X.isometric s) γ hγ).2.1 0

theorem actualKillingInitialCurveZero {n : ℕ} {F : SphereMetric (Fin (n+1))}
    (X : KillingVariation F) (γ : ℝ→Vec (Fin (n+1))) (hγ : UnitGeodesic n F γ) :
    actualKillingInitialCurve X γ 0=(γ 0,deriv γ 0) := by
  have he : (fun t=>(X.flow 0).f (γ t))=γ :=
    funext (fun t=>X.initial _ (hγ.2.1 t).1)
  apply Prod.ext
  · exact congrFun he 0
  · change deriv (fun t=>(X.flow 0).f (γ t)) 0=deriv γ 0
    rw [he]

theorem actualKillingInitialCurveDifferentiableAt {n : ℕ} (hn : 1<n)
    {F : SphereMetric (Fin (n+1))} (X : KillingVariation F)
    (γ : ℝ→Vec (Fin (n+1))) (hγ : UnitGeodesic n F γ) :
    DifferentiableAt ℝ (actualKillingInitialCurve X γ) 0 := by
  obtain ⟨C,q₀,hq₀,hx⟩ := actualRoundSphereAtlas n (γ 0) (hγ.2.1 0).1
  have ht : γ 0∈C.X '' C.U := ⟨q₀,hq₀,hx⟩
  let q := fun t=>C.Y (γ t)
  have hq := geodesicChartVelocity F C γ hγ 0 ht
  let v := deriv q 0
  let A := fun p : ℝ×Vec (Fin n)=>(X.flow p.1).f (C.X p.2)
  let B := fun s=>fderiv ℝ A (s,q 0) (0,v)
  have hA := actualKillingJointSmoothInChartAtZero hn X C (q 0) hq.1
  have hB : ContDiffAt ℝ ∞ B 0 := ((hA.fderiv_right (by simp)).comp 0
    (contDiffAt_id.prodMk contDiffAt_const)).clm_apply contDiffAt_const
  have hE : ∀ᶠ s in nhds (0:ℝ),deriv (fun t=>(X.flow s).f (γ t)) 0=B s := by
    have hm : Tendsto (fun s : ℝ=>(s,q 0)) (nhds 0) (nhds (0,q 0)) :=
      continuous_id.continuousAt.prodMk continuousAt_const
    have hD : ∀ᶠ s in nhds 0,DifferentiableAt ℝ A (s,q 0) := by
      have hA1 : ContDiffAt ℝ 1 A (0,q 0) := hA.of_le (by simp)
      filter_upwards [hm.eventually (hA1.eventually (by simp))] with s hs
      exact hs.differentiableAt (by simp)
    obtain ⟨U,hU,hCU⟩ := C.relativelyOpen
    have h0U : γ 0∈U := by rw [hCU] at ht;exact ht.1
    have hNear : ∀ᶠ t in nhds 0,γ t∈C.X '' C.U := by
      filter_upwards [hγ.1.continuous.continuousAt.eventually (hU.mem_nhds h0U)] with t ht
      rw [hCU]
      exact ⟨ht,(hγ.2.1 t).1⟩
    filter_upwards [hD] with s hs
    have hC := hs.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const (0:ℝ) s).prodMk (hq.2.1.differentiableAt (by simp)).hasDerivAt)
    have he : (fun t=>A (s,q t))=ᶠ[nhds 0](fun t=>(X.flow s).f (γ t)) := by
      filter_upwards [hNear] with t ht
      change (X.flow s).f (C.X (C.Y (γ t)))=_
      rw [C.rightInverse _ ht]
    exact (hC.congr_of_eventuallyEq he.symm).deriv
  exact ((X.smoothOrbit (γ 0) (hγ.2.1 0).1).differentiable (by simp) (0:ℝ)).prodMk
    ((hB.differentiableAt (by simp)).congr_of_eventuallyEq hE)

theorem actualKillingAsCompleteFlowVariation {n : ℕ} (hn : 1<n)
    {F : SphereMetric (Fin (n+1))} (X : KillingVariation F)
    (γ : ℝ→Vec (Fin (n+1))) (hγ : UnitGeodesic n F γ) :
    let hAtlas := actualRoundSphereAtlas n
    let P := actualUnitFlowFamily F hAtlas
    let z := (γ 0,deriv γ 0)
    let c := actualKillingInitialCurve X γ
    let u := deriv c 0
    HasDerivAt c u 0 ∧ c 0=z ∧ (∀ s,c s∈finslerUnitTangentLocus F) ∧
      (∀ t,P.flow z t=(γ t,deriv γ t)) ∧
      (∀ t,KillingField X (γ t)=(actualFamilyVariation P z u t).1) := by
  let hAtlas := actualRoundSphereAtlas n
  let P := actualUnitFlowFamily F hAtlas
  let z := (γ 0,deriv γ 0)
  let c := actualKillingInitialCurve X γ
  let u := deriv c 0
  have hc : HasDerivAt c u 0 := (actualKillingInitialCurveDifferentiableAt hn X γ hγ).hasDerivAt
  have hc0 : c 0=z := actualKillingInitialCurveZero X γ hγ
  refine ⟨hc,hc0,actualKillingInitialCurveUnit X γ hγ,
    actualGeodesicIdentifiedWithUnitFlow F hAtlas P γ hγ,?_⟩
  intro t
  have h := (actualFamilyVariationFromCurve P z u c hc0 hc t)
  have hfirst := (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp_hasDerivAt 0 h
  have he : (fun s=>(P.flow (c s) t).1)=(fun s=>(X.flow s).f (γ t)) := by
    funext s
    exact congrArg Prod.fst (actualGeodesicIdentifiedWithUnitFlow F hAtlas P
      (fun t=>(X.flow s).f (γ t))
      (actualArbitraryIsometryUnitGeodesic F (X.flow s) (X.isometric s) γ hγ) t)
  change HasDerivAt (fun s=>(P.flow (c s) t).1) (actualFamilyVariation P z u t).1 0 at hfirst
  rw [he] at hfirst
  exact hfirst.deriv

theorem actualGeneralKillingMomentumGoal : KillingMomentumGoal := by
  intro n hn F X γ hγ t
  let hAtlas := actualRoundSphereAtlas n
  let P := actualUnitFlowFamily F hAtlas
  let z := (γ 0,deriv γ 0)
  let c := actualKillingInitialCurve X γ
  let u := deriv c 0
  obtain ⟨hc,hc0,hcK,hP,hJ⟩ := actualKillingAsCompleteFlowVariation hn X γ hγ
  have h := actualAngularVariationMomentumDerivative P z u (hγ.2.1 0) c hc0 hc
    (Filter.Eventually.of_forall hcK)
  have hD : ∀ t,HasDerivAt (KillingMomentum X γ) 0 t := by
    intro t
    have he : (fun r=>fderiv ℝ (energy F.F (P.flow z r).1) (P.flow z r).2
      (actualFamilyVariation P z u r).1)=KillingMomentum X γ := by
      funext r
      rw [hP r,←hJ r]
      rfl
    have ht := h t
    rwa [he] at ht
  exact zeroDerivativeGlobal _ hD t 0

theorem actualGeneralNormalKillingJacobiGoal : NormalKillingJacobiGoal := by
  intro n hn F X γ hγ hzero
  let hAtlas := actualRoundSphereAtlas n
  let P := actualUnitFlowFamily F hAtlas
  let z := (γ 0,deriv γ 0)
  let c := actualKillingInitialCurve X γ
  let u := deriv c 0
  obtain ⟨hc,hc0,hcK,hP,hJ⟩ := actualKillingAsCompleteFlowVariation hn X γ hγ
  have hγP : (fun t=>(P.flow z t).1)=γ := funext (fun t=>congrArg Prod.fst (hP t))
  have hK : (fun t=>KillingField X (γ t))=(fun t=>(actualFamilyVariation P z u t).1) := funext hJ
  refine ⟨?_,?_,?_⟩
  · rw [hK]
    exact contDiff_fst.comp (actualFamilyVariationSmooth P z u)
  · intro t
    have ht := actualFamilyVariationTangent P z u (hγ.2.1 0) c hc0 hc
      (Filter.Eventually.of_forall hcK) t
    rw [hP t,←hJ t] at ht
    refine ⟨ht,?_⟩
    have hv : deriv γ t≠0 := by
      intro h
      have hF := (hγ.2.1 t).2.2
      rw [h,F.zero _ (hγ.2.1 t).1] at hF
      norm_num at hF
    rw [energyHessianEulerActual F _ _ _ (hγ.2.1 t).1 (hγ.2.1 t).2.1 ht hv]
    exact (actualGeneralKillingMomentumGoal n hn F X γ hγ t).trans hzero
  · intro C t ht
    have h := actualAngularVariationChartJacobi P z u (hγ.2.1 0) c hc0 hc
      (Filter.Eventually.of_forall hcK) C t (by rw [hP t];exact ht)
    rw [hγP,←hK] at h
    exact h

end
end HomogeneousRanders
