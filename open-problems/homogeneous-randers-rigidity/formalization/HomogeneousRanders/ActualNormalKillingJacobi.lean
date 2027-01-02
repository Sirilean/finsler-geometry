import HomogeneousRanders.ActualPhaseJacobi

/-!
# The actual isotropy Killing fields are normal Jacobi fields

The fields are globally smooth linear maps applied to the actual
geodesic. Normality was proved by genuine Noether conservation.
In each chart, the coordinate field is the phase derivative of the
true chart isometry; the canonical phase linearization supplies its
actual Jacobi equation. Unit generators suffice; arbitrary
imaginary generators follow by linear scaling.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ContDiff

theorem chartKillingPhaseDerivative {k n : ℕ}
    (C : SphereChart (QIndex k) n) (e : QVec k) (ξ : Q4)
    (q : Vec (Fin n)) (hq : q∈C.U) :
    deriv (fun s => chartLinePhaseAction C e ξ s q) 0=
      fderiv ℝ C.Y (C.X q) (qIsotropyField e ξ (C.X q)) := by
  have hYdom : C.X q∈C.Ydomain := C.imageInYdomain ⟨q,hq,rfl⟩
  have hY := (C.smoothY.contDiffAt (C.YdomainOpen.mem_nhds hYdom)).differentiableAt (by simp)
  have hphase := qLinePhaseOrbitDerivative e ξ (C.X q)
  have h0 : qLinePhaseAct e ξ 0 (C.X q)=C.X q := by
    unfold qLinePhaseAct
    rw [qUnitPhaseZero,qLineTurnIdentity,realQuaternionRoundTrip]
  have hY' : HasFDerivAt C.Y (fderiv ℝ C.Y (C.X q)) (qLinePhaseAct e ξ 0 (C.X q)) := by
    rw [h0]
    exact hY.hasFDerivAt
  exact (hY'.comp_hasDerivAt (0:ℝ) hphase).deriv

theorem actualNormalJacobiUnitIsotropy {k : ℕ}
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (n : ℕ) (hAtlas : HasAtlas (ι:=QIndex k) n)
    (e : QVec k) (he : qHerm e e=Q4.one) (ξ : Q4)
    (hξ : Q4.Imaginary ξ) (hu : Q4.sqNorm ξ=1)
    (γ : ℝ → Vec (QIndex k)) (hγ : UnitGeodesic n F γ)
    (hzero : qHerm e (fromReal (γ 0))=Q4.zero) :
    NormalJacobi n F γ (fun r => qIsotropyField e ξ (γ r)) := by
  let J := fun r => qIsotropyField e ξ (γ r)
  let A := (spLinear (qIsotropyMatrix e ξ)).toContinuousLinearMap
  have hEq : J=(fun r => A (γ r)) := funext (fun r => (qIsotropyMatrixAction e ξ (γ r)).symm)
  refine ⟨?_,?_,?_⟩
  · change ContDiff ℝ ∞ J
    rw [hEq]
    exact A.contDiff.comp hγ.1
  · intro t
    exact ⟨qIsotropyFieldTangent e ξ hξ (γ t),
      actualIsotropyNormalHessian F hF n hAtlas e he γ hγ hzero ξ hξ t⟩
  · intro C t ht
    let q := fun r => C.Y (γ r)
    let j := fun r => fderiv ℝ C.Y (γ r) (J r)
    let jphase := fun r => deriv (fun s => chartLinePhaseAction C e ξ s (q r)) 0
    let L := chartEnergy F C
    have hqt := geodesicChartVelocity F C γ hγ t ht
    have hgeo := hγ.2.2 C t ht
    have hphase := actualPhaseCanonicalJacobiAt F hF C e he ξ hξ hu q t
      hqt.1 hqt.2.2.2 hqt.2.1 hgeo
    obtain ⟨V,hV,himage⟩ := C.relativelyOpen
    have htV : γ t∈V := by rw [himage] at ht; exact ht.1
    have hnear : ∀ᶠ r in nhds t, γ r∈C.X '' C.U := by
      filter_upwards [hγ.1.continuous.continuousAt.eventually (hV.mem_nhds htV)] with r hr
      rw [himage]
      exact ⟨hr,(hγ.2.1 r).1⟩
    have hevent : jphase =ᶠ[nhds t] j := by
      filter_upwards [hnear] with r hr
      have hqr : q r∈C.U := chartInverseInDomain C _ hr
      have hbase : C.X (q r)=γ r := C.rightInverse _ hr
      change deriv (fun s => chartLinePhaseAction C e ξ s (q r)) 0=_
      rw [chartKillingPhaseDerivative C e ξ (q r) hqr,hbase]
    have hfirst : deriv jphase=ᶠ[nhds t] deriv j := by
      filter_upwards [hevent.eventuallyEq_nhds] with r hr
      exact hr.deriv_eq
    have hsecond := hfirst.deriv_eq
    have hfirstt := hevent.deriv_eq
    have hval := hevent.eq_of_nhds
    change deriv (deriv jphase) t=(-2:ℝ) •
      (fderiv ℝ (fun p => spray L p (deriv q t)) (q t) (jphase t)+
       fderiv ℝ (spray L (q t)) (deriv q t) (deriv jphase t)) at hphase
    rwa [hsecond,hfirstt,hval] at hphase

end
end HomogeneousRanders
