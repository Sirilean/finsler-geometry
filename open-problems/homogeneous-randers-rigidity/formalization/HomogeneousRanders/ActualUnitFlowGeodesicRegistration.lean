import HomogeneousRanders.ActualGlobalUnitGeodesicProof
import HomogeneousRanders.ActualAngularInitialCurve

/-! The genuine coordinate geodesic and the common smooth
ambient flow have exactly the same phase. This registers the
single initial-value family to the original UnitGeodesic,
not merely to an independently selected ambient ODE. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set

theorem actualGeodesicPhaseDerivative {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n)
    (γ : ℝ→Vec ι) (hγ : UnitGeodesic n F γ) (t : ℝ) :
    HasDerivAt (fun r=>(γ r,deriv γ r))
      (intrinsicAmbientField F hAtlas (γ t,deriv γ t)) t := by
  obtain ⟨C,q₀,hq₀,hx⟩ := hAtlas (γ t) (hγ.2.1 t).1
  have ht : γ t∈C.X '' C.U := ⟨q₀,hq₀,hx⟩
  let q := fun r=>C.Y (γ r)
  let v := deriv q
  have hu := geodesicChartVelocity F C γ hγ t ht
  have hqd := (hu.2.1.differentiableAt (by simp)).hasDerivAt
  have hvd : HasDerivAt v ((-2:ℝ) • spray (chartEnergy F C) (q t) (v t)) t := by
    have hvS : ContDiffAt ℝ ∞ v t := (hu.2.1.fderiv_right (by simp)).clm_apply (contDiffAt_const (c:=(1:ℝ)))
    have h := (hvS.differentiableAt (by simp)).hasDerivAt
    unfold v q at h
    rw [hγ.2.2 C t ht] at h
    exact h
  obtain ⟨U,hU,himage⟩ := C.relativelyOpen
  have htU : γ t∈U := by rw [himage] at ht; exact ht.1
  have hnear : ∀ᶠ r in nhds t, γ r∈C.X '' C.U := by
    filter_upwards [hγ.1.continuous.continuousAt.eventually (hU.mem_nhds htU)] with r hr
    rw [himage]
    exact ⟨hr,(hγ.2.1 r).1⟩
  have hvel : (fun r=>fderiv ℝ C.X (q r) (v r))=ᶠ[nhds t] (deriv γ) := by
    filter_upwards [hnear] with r hr
    exact (geodesicChartVelocity F C γ hγ r hr).2.2.1
  have hY := chartAmbientVelocityDerivative F C q v t hu.1 hqd hvd
  have hY' := hY.congr_of_eventuallyEq hvel.symm
  have hγd := (hγ.1.differentiable (by simp) t).hasDerivAt
  have h := hγd.prodMk hY'
  rw [intrinsicAmbientFieldOnChart F hAtlas C _ (hγ.2.1 t) ht]
  change HasDerivAt (fun r=>(γ r,deriv γ r))
    (deriv γ t,chartAmbientAcceleration F C (q t)
      (fderiv ℝ C.Y (γ t) (deriv γ t))) t
  have hv : v t=fderiv ℝ C.Y (γ t) (deriv γ t) := by
    have hh := ((C.smoothY.contDiffAt (C.YdomainOpen.mem_nhds (C.imageInYdomain ht))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t hγd
    exact hh.deriv
  rw [←hv];exact h

theorem actualSmoothFlowProjectsUnitGeodesic {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n)
    (A : (Vec ι×Vec ι)→Vec ι×Vec ι) (hA : ContDiff ℝ ∞ A)
    (hK : HasCompactSupport A)
    (hEq : EqOn (intrinsicAmbientField F hAtlas) A (finslerUnitTangentLocus F))
    (flow : (Vec ι×Vec ι)→ℝ→Vec ι×Vec ι)
    (h0 : ∀ z,flow z 0=z)
    (hD : ∀ z t, HasDerivAt (flow z) (A (flow z t)) t)
    (z : Vec ι×Vec ι) (hz : z∈finslerUnitTangentLocus F) :
    UnitGeodesic n F (fun t=>(flow z t).1) ∧
    (∀ t, deriv (fun r=>(flow z r).1) t=(flow z t).2) := by
  obtain ⟨γ,hγ,hγ0,hγd0⟩ := actualGlobalUnitGeodesic F hAtlas z.1 z.2 hz.1 hz.2.1 hz.2.2
  let u := fun t=>(γ t,deriv γ t)
  obtain ⟨L,hL⟩ := hA.lipschitzWith_of_hasCompactSupport hK (by simp)
  have hu : ∀ t, HasDerivAt u (A (u t)) t := by
    intro t
    have hh := actualGeodesicPhaseDerivative F hAtlas γ hγ t
    rw [hEq (hγ.2.1 t)] at hh
    exact hh
  have hinit : u 0=z := by unfold u;rw [hγ0,hγd0]
  have he := globalLipschitzODEUnique A L hL (flow z) u (hD z) hu ((h0 z).trans hinit.symm)
  have hf : (fun t=>(flow z t).1)=γ := funext (fun t=>congrArg Prod.fst (he t))
  rw [hf]
  refine ⟨hγ,?_⟩
  intro t
  exact (congrArg Prod.snd (he t)).symm

end
end HomogeneousRanders
