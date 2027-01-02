import HomogeneousRanders.IsometryMixedDerivatives

/-!
# Actual global Noether momentum for quaternionic isotropy

Coordinate chart momentum agrees with the ambient fibre derivative
on the actual tangent velocity and coordinate variation. The local
derivative-zero proof is transported through the true chart inverse.
This yields the global conserved momentum of the constructed
quaternionic Killing fields.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology
open scoped BigOperators

theorem chartPhaseKillingPushforward {k n : ℕ}
    (C : SphereChart (QIndex k) n) (e : QVec k) (he : qHerm e e=Q4.one)
    (ξ : Q4) (hξ : Q4.Imaginary ξ) (hu : Q4.sqNorm ξ=1)
    (q : Vec (Fin n)) (hq : q∈C.U) :
    fderiv ℝ C.X q (deriv (fun s => chartLinePhaseAction C e ξ s q) 0)=
      qIsotropyField e ξ (C.X q) := by
  let a := fun s => chartLinePhaseAction C e ξ s q
  have ha0 : a 0=q := chartLinePhaseIdentity C e ξ q hq
  have hmap : ContDiffAt ℝ ∞ (fun s : ℝ => (s,q)) 0 := by fun_prop
  have hs := (chartLinePhaseJointSmoothAt C e ξ q hq).comp 0 hmap
  have ha := (hs.differentiableAt (by simp)).hasDerivAt
  have hX := (C.smoothX.contDiffAt (C.openU.mem_nhds hq)).differentiableAt (by simp)
  have hX0 : HasFDerivAt C.X (fderiv ℝ C.X q) (a 0) := by rw [ha0]; exact hX.hasFDerivAt
  have hleft := hX0.comp_hasDerivAt (0:ℝ) ha
  have hright := qLinePhaseOrbitDerivative e ξ (C.X q)
  have hnear := chartLinePhaseStaysInChart C e he ξ hξ hu q hq
  have hm : Tendsto (fun s : ℝ => (s,q)) (nhds 0) (nhds (0,q)) :=
    continuous_id.continuousAt.prodMk continuousAt_const
  have heq : (fun s => qLinePhaseAct e ξ s (C.X q)) =ᶠ[nhds 0] (fun s => C.X (a s)) := by
    filter_upwards [hm.eventually hnear] with s hs
    change qLinePhaseAct e ξ s (C.X q)=C.X (C.Y (qLinePhaseAct e ξ s (C.X q)))
    exact (C.rightInverse _ hs).symm
  exact hleft.unique (hright.congr_of_eventuallyEq heq.symm)

theorem chartMomentumPairingActual {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (q v J : Vec (Fin n)) (hq : q∈C.U) (hv : v≠0) :
    (∑ i, dY (chartEnergy F C) q v i*J i)=
      fderiv ℝ (energy F.F (C.X q)) (fderiv ℝ C.X q v) (fderiv ℝ C.X q J) := by
  let A := fderiv ℝ (chartEnergy F C q) v
  have he := derivativeCoordinateExpansion A J
  conv_lhs at he => unfold A; rw [chartEnergyFirstDerivative F C q v hq hv]
  change fderiv ℝ (energy F.F (C.X q)) (fderiv ℝ C.X q v) (fderiv ℝ C.X q J)=
    ∑ i, J i*dY (chartEnergy F C) q v i at he
  rw [he]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Near an actual geodesic point, the chart inverse represents both
the geodesic and its tangent velocity. -/
theorem geodesicChartVelocity {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (γ : ℝ → Vec ι) (hγ : UnitGeodesic n F γ) (t : ℝ)
    (ht : γ t∈C.X '' C.U) :
    let q := fun r => C.Y (γ r)
    q t∈C.U ∧ ContDiffAt ℝ ∞ q t ∧
      fderiv ℝ C.X (q t) (deriv q t)=deriv γ t ∧ deriv q t≠0 := by
  let q := fun r => C.Y (γ r)
  have hq : q t∈C.U := chartInverseInDomain C (γ t) ht
  have hY := C.smoothY.contDiffAt (C.YdomainOpen.mem_nhds (C.imageInYdomain ht))
  have hs : ContDiffAt ℝ ∞ q t := hY.comp t hγ.1.contDiffAt
  obtain ⟨V,hV,himage⟩ := C.relativelyOpen
  have htV : γ t∈V := by rw [himage] at ht; exact ht.1
  have hnear : ∀ᶠ r in nhds t, γ r∈C.X '' C.U := by
    filter_upwards [hγ.1.continuous.continuousAt.eventually (hV.mem_nhds htV)] with r hr
    rw [himage]
    exact ⟨hr,(hγ.2.1 r).1⟩
  have hevent : γ =ᶠ[nhds t] (fun r => C.X (q r)) := by
    filter_upwards [hnear] with r hr
    exact (C.rightInverse _ hr).symm
  have hX := (C.smoothX.contDiffAt (C.openU.mem_nhds hq)).differentiableAt (by simp)
  have hleft := hX.hasFDerivAt.comp_hasDerivAt t (hs.differentiableAt (by simp)).hasDerivAt
  have hright := (hγ.1.differentiable (by simp) t).hasDerivAt
  have hvel := hleft.unique (hright.congr_of_eventuallyEq hevent.symm)
  have hne : deriv q t≠0 := by
    intro h
    rw [h,map_zero] at hvel
    have hu := (hγ.2.1 t).2.2
    rw [←hvel,F.zero (γ t) (hγ.2.1 t).1] at hu
    norm_num at hu
  exact ⟨hq,hs,hvel,hne⟩

/-- The actual ambient momentum of the quaternionic Killing field
has derivative zero at every point of an actual unit geodesic. -/
theorem quaternionicKillingMomentumDerivative {k : ℕ}
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (n : ℕ) (hAtlas : HasAtlas (ι:=QIndex k) n)
    (e : QVec k) (he : qHerm e e=Q4.one)
    (ξ : Q4) (hξ : Q4.Imaginary ξ) (hu : Q4.sqNorm ξ=1)
    (γ : ℝ → Vec (QIndex k)) (hγ : UnitGeodesic n F γ) (t : ℝ) :
    HasDerivAt (fun r => fderiv ℝ (energy F.F (γ r)) (deriv γ r)
      (qIsotropyField e ξ (γ r))) 0 t := by
  obtain ⟨C,q₀,hq₀,hX₀⟩ := hAtlas (γ t) (hγ.2.1 t).1
  have ht : γ t∈C.X '' C.U := ⟨q₀,hq₀,hX₀⟩
  let q := fun r => C.Y (γ r)
  let J := fun r => deriv (fun s => chartLinePhaseAction C e ξ s (q r)) 0
  have hq := geodesicChartVelocity F C γ hγ t ht
  have hqd := (hq.2.1.differentiableAt (by simp)).hasDerivAt
  have hds : ContDiffAt ℝ ∞ (deriv q) t := (hq.2.1.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  have hqdd := (hds.differentiableAt (by simp)).hasDerivAt
  have hgeo := hγ.2.2 C t ht
  have hlocal := actualLocalPhaseNoether F hF C e he ξ hξ hu q t hq.1 hq.2.2.2 hqd hqdd hgeo
  obtain ⟨V,hV,himage⟩ := C.relativelyOpen
  have htV : γ t∈V := by rw [himage] at ht; exact ht.1
  have hnear : ∀ᶠ r in nhds t, γ r∈C.X '' C.U := by
    filter_upwards [hγ.1.continuous.continuousAt.eventually (hV.mem_nhds htV)] with r hr
    rw [himage]
    exact ⟨hr,(hγ.2.1 r).1⟩
  have hevent : (fun r => ∑ i, dY (chartEnergy F C) (q r) (deriv q r) i*J r i)
      =ᶠ[nhds t] (fun r => fderiv ℝ (energy F.F (γ r)) (deriv γ r)
        (qIsotropyField e ξ (γ r))) := by
    filter_upwards [hnear] with r hr
    have hv := geodesicChartVelocity F C γ hγ r hr
    have hbase : C.X (q r)=γ r := C.rightInverse _ hr
    rw [chartMomentumPairingActual F C (q r) (deriv q r) (J r) hv.1 hv.2.2.2,
      chartPhaseKillingPushforward C e he ξ hξ hu (q r) hv.1,
      hbase,hv.2.2.1]
  exact hlocal.congr_of_eventuallyEq hevent.symm

theorem actualQuaternionicKillingMomentumConstant {k : ℕ}
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (n : ℕ) (hAtlas : HasAtlas (ι:=QIndex k) n)
    (e : QVec k) (he : qHerm e e=Q4.one)
    (ξ : Q4) (hξ : Q4.Imaginary ξ) (hu : Q4.sqNorm ξ=1)
    (γ : ℝ → Vec (QIndex k)) (hγ : UnitGeodesic n F γ) :
    ∀ t, fderiv ℝ (energy F.F (γ t)) (deriv γ t) (qIsotropyField e ξ (γ t))=
      fderiv ℝ (energy F.F (γ 0)) (deriv γ 0) (qIsotropyField e ξ (γ 0)) := by
  intro t
  exact zeroDerivativeGlobal _
    (fun r => quaternionicKillingMomentumDerivative F hF n hAtlas e he ξ hξ hu γ hγ r) t 0

end
end HomogeneousRanders
