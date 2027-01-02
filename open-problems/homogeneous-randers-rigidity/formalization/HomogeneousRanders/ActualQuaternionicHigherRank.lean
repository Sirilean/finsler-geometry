import HomogeneousRanders.ActualConstantRadialProfile

/-! Complete source candidate of the higher quaternionic rank
(k≥2) part of the normalized constant-flag main theorem. It
uses only the original Sp-invariance and constant flag curvature
one, and returns the original unique wind and strict inequality.
The distinct k=1 SU(2) body argument is not assumed here. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem actualQuaternionicHigherRankRigidity {k : ℕ}
    (hk : 2≤k) (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (hK : ConstantFlag (4*k-1) F 1) : QuaternionicConclusion F := by
  let w := imag3 (phiGrad hk F 0)
  have hw : Q4.Imaginary w := imag3Imaginary _
  apply quaternionicConclusionFromUnitFormula (by omega : 1≤k) F w hw
  intro x n hx hn hnn
  let v := qHerm (fromReal x) (fromReal n)
  have hv : Q4.Imaginary v := qMomentImaginary x n hn
  have hvn : Q4.sqNorm v≤1 := unitMomentBound x n hx hnn
  have hvc : dot (imagCoordinates v) (imagCoordinates v)≤1 := by
    rwa [imagCoordinatesNorm v hv]
  rw [actualUnitSupportOrbitFormula hk F hF x n hx hn hnn]
  change phiFromSupport hk F (imagCoordinates v)=1+dot n (rightAct x w)
  rw [actualConstantClosedProfileAffine hk F hF hK _ hvc,←qMomentPairingActual]
  have he : imagCoordinates w=phiGrad hk F 0 := by
    funext i
    fin_cases i <;> simp [w,imag3,imagCoordinates]
  rw [←he,imaginaryPairingCoordinates w v hw hv]
  simp [Q4.ip,mul_comm,v]

end
end HomogeneousRanders
