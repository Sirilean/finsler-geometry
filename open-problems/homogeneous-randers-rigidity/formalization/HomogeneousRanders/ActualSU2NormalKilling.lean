import HomogeneousRanders.ActualNormalKillingJacobi
import HomogeneousRanders.ActualSU2NormalizedWronskian

/-! The actual rank-one left-action Killing fields are normal
Jacobi when perpendicular to the initial body momentum.
Unlike the isotropy branch, these fields do not vanish
initially; normality follows from actual conserved momentum. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

theorem actualNormalJacobiUnitFieldFromZeroMomentum {k : ℕ}
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (n : ℕ)
    (e : QVec k) (he : qHerm e e=Q4.one) (ξ : Q4)
    (hξ : Q4.Imaginary ξ) (hu : Q4.sqNorm ξ=1)
    (γ : ℝ → Vec (QIndex k)) (hγ : UnitGeodesic n F γ)
    (hzero : ∀ t, fderiv ℝ (energy F.F (γ t)) (deriv γ t)
      (qIsotropyField e ξ (γ t))=0) :
    NormalJacobi n F γ (fun r => qIsotropyField e ξ (γ r)) := by
  let J := fun r => qIsotropyField e ξ (γ r)
  let A := (spLinear (qIsotropyMatrix e ξ)).toContinuousLinearMap
  have hEq : J=(fun r => A (γ r)) := funext (fun r => (qIsotropyMatrixAction e ξ (γ r)).symm)
  refine ⟨?_,?_,?_⟩
  · change ContDiff ℝ ∞ J
    rw [hEq]
    exact A.contDiff.comp hγ.1
  · intro t
    refine ⟨qIsotropyFieldTangent e ξ hξ (γ t),?_⟩
    have ht := hγ.2.1 t
    have hv : deriv γ t≠0 := by
      intro h
      have hu := ht.2.2
      rw [h,F.zero _ ht.1] at hu
      norm_num at hu
    rw [energyHessianEulerActual F (γ t) (deriv γ t) _ ht.1 ht.2.1
      (qIsotropyFieldTangent e ξ hξ _) hv]
    exact hzero t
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


theorem actualSU2NormalKilling (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (γ : ℝ → Vec (QIndex 1)) (hγ : UnitGeodesic 3 F γ)
    (hγ0 : γ 0=baseX (by decide : 1≤1)) (n u : Vec (Fin 3))
    (hu : dot u u=1) (hnu : dot n u=0)
    (hN0 : roundUnitMomentum F (γ 0) (deriv γ 0)=su2BodyRightLinear (γ 0) n) :
    NormalJacobi 3 F γ (fun t =>
      qIsotropyField (fromReal (baseX (by decide : 1≤1))) (imag3 u) (γ t)) := by
  let e := fromReal (baseX (by decide : 1≤1))
  let ξ := imag3 u
  have he : qHerm e e=Q4.one := qHermUnitFromSphere _ (quaternionicBaseXUnit _)
  have hξ : Q4.Imaginary ξ := rfl
  have hξ1 : Q4.sqNorm ξ=1 := (imag3Norm u).trans hu
  let P := primalMomentum F (γ 0) (deriv γ 0)
  let R := roundLength P
  let N := roundUnitMomentum F (γ 0) (deriv γ 0)
  have hpne : P≠0 := actualUnitMomentumNonzero F _ _ (hγ.2.1 0).1
    (hγ.2.1 0).2.1 (hγ.2.1 0).2.2
  have hr : 0<R := roundLengthPositive _ hpne
  have hP : P=R • N := by
    change P=R • (R⁻¹ • P)
    rw [smul_smul,mul_inv_cancel₀ (ne_of_gt hr),one_smul]
  have hX : qIsotropyField e ξ (γ 0)=su2BodyRightLinear (γ 0) u := by
    apply (Function.LeftInverse.injective putGetQ1)
    rw [su2LeftKillingFieldActual]
    change Q4.mul (imag3 u) (getQ1 (γ 0))=getQ1 (rightAct (γ 0) (imag3 u))
    rw [getQ1RightAction,hγ0,getQ1Base,Q4.mulOne,Q4.oneMul]
  have hzero : fderiv ℝ (energy F.F (γ 0)) (deriv γ 0) (qIsotropyField e ξ (γ 0))=0 := by
    rw [←primalMomentumPairing F _ _ _ (hγ.2.1 0).1
      (qIsotropyFieldTangent e ξ hξ _)]
    change dot P (qIsotropyField e ξ (γ 0))=0
    change N = su2BodyRightLinear (γ 0) n at hN0
    rw [hP,dotSmulLeft,hN0,hX,su2RightLinearPairing (γ 0) (hγ.2.1 0).1,hnu,mul_zero]
  have hzeroAll : ∀ t, fderiv ℝ (energy F.F (γ t)) (deriv γ t)
      (qIsotropyField e ξ (γ t))=0 := by
    intro t
    exact (actualQuaternionicKillingMomentumConstant F hF 3 hAtlas e he ξ hξ hξ1 γ hγ t).trans hzero
  exact actualNormalJacobiUnitFieldFromZeroMomentum F hF 3 e he ξ hξ hξ1 γ hγ hzeroAll

end
end HomogeneousRanders
