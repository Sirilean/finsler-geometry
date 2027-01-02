import HomogeneousRanders.ActualGlobalUnitGeodesicProof

/-! The canonical unit geodesic velocity equals the genuine
Hamiltonian support gradient on a mixed cotangent fibre. No
right-invariance of the norm is needed. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology

theorem actualMixedUnitVelocityFormula {k : ℕ}
    (hk : 2≤k) (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (x y : Vec (QIndex k)) (hx : OnSphere x) (hy : Tangent x y) (hu : F.F x y=1)
    (hinside : let p := primalMomentum F x y
      dot ((roundLength p)⁻¹ • momentCoordinates x p)
          ((roundLength p)⁻¹ • momentCoordinates x p)<1) :
    let p := primalMomentum F x y
    let R := roundLength p
    let v := R⁻¹ • momentCoordinates x p
    let c := phiC hk F v
    let ζ := imag3 (phiGrad hk F v)
    y=(c/R) • p+rightAct x ζ := by
  let p := primalMomentum F x y
  let R := roundLength p
  let v := R⁻¹ • momentCoordinates x p
  let c := phiC hk F v
  let ζ := imag3 (phiGrad hk F v)
  let Y := (c/R) • p+rightAct x ζ
  have hP := actualUnitMomentumLegendre F x y hx hy hu
  have hp : Tangent x p := hP.1
  have hpn : p≠0 := actualUnitMomentumNonzero F x y hx hy hu
  have hφ := (mixedProfileSmoothAt hk F v hinside).differentiableAt (by simp)
  have hds := (actualAmbientSupportSmooth F x p hx hp hpn).differentiableAt (by simp)
  have hmax : dot p y=support F.F x p := hP.2.2.trans hP.2.1.symm
  have hY : Tangent x Y := by
    change dot x ((c/R) • p+rightAct x ζ)=0
    rw [dotAddRight,dotSmulRight,show dot x p=0 from hp,mul_zero]
    have hh := rightActSkewActual x x ζ (imag3Imaginary _)
    rw [dotSwapActual (rightAct x ζ) x] at hh
    linarith
  have hpair : ∀ w, Tangent x w → dot w y=dot w Y := by
    intro w hw
    have hvar : CotangentVariation x p 0 w := by
      exact ⟨by simp [dot],by simpa [dot] using hw⟩
    have hd := actualMixedHamiltonianOmegaDifferential hk F x p 0 w hpn hvar hφ
    change HasDerivAt (fun t : ℝ => mixedHamiltonianExtension hk F (x+t • (0:Vec (QIndex k))) (p+t • w))
      (canonicalOmega Y ((-c*R) • x+rightAct p ζ) 0 w) 0 at hd
    have hdot := supportDifferentialAtActualMax F x p y hx hp hpn hy hu.le hmax hds w
    have hline := affineHasDerivAt p w 0
    have hs := hds.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hline (by simp)
    rw [hdot] at hs
    have hevent : (fun t : ℝ => mixedHamiltonianExtension hk F (x+t • (0:Vec (QIndex k))) (p+t • w))
        =ᶠ[nhds 0] (fun t => support F.F x (p+t • w)) := by
      have hne : ∀ᶠ t : ℝ in nhds 0, p+t • w≠0 := by
        have hcont : Continuous (fun t : ℝ => p+t • w) := by fun_prop
        exact hcont.continuousAt.eventually_ne (by simpa using hpn)
      filter_upwards [hne] with t ht
      simp only [smul_zero,add_zero]
      exact mixedHamiltonianExtensionActual hk F hF x (p+t • w) hx (tangentAffine x p w hp hw t) ht
    have hh := hs.unique (hd.congr_of_eventuallyEq hevent.symm)
    have hz (z : Vec (QIndex k)) : dot z 0=0 := by simp [dot]
    simpa [canonicalOmega,hz,dotSwapActual] using hh
  have hdiff : Tangent x (y-Y) := by
    change dot x (y-Y)=0
    rw [dotSubRight,show dot x y=0 from hy,show dot x Y=0 from hY,sub_zero]
  have hzero := hpair (y-Y) hdiff
  have hz : dot (y-Y) (y-Y)=0 := by
    rw [dotSubRight,hzero,sub_self]
  have he : y-Y=0 := by
    by_contra h
    exact (ne_of_gt (roundDotSelfPositive (y-Y) h)) hz
  exact sub_eq_zero.mp he

end
end HomogeneousRanders
