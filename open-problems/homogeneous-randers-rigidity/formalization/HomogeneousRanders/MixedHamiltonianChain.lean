import HomogeneousRanders.MixedSupportOrbit

/-!
# Chain rule for the actual mixed Hamiltonian

The fixed-basepoint profile and vertical coordinates were obtained
from the actual invariant support in MixedSupportOrbit. Here the
ambient extension R*phi(V/R) is differentiated exactly, and the
differential terms are paired with the constrained cotangent
Hamiltonian vector field. Smoothness of the profile is an explicit
local analytic obligation, not an extra premise of the final theorem.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators

def momentCoordinates {k : ℕ} (x p : Vec (QIndex k)) : Vec (Fin 3) :=
  imagCoordinates (qHerm (fromReal x) (fromReal p))

def momentDirectionalRate {k : ℕ} (x p u w : Vec (QIndex k)) : Vec (Fin 3) :=
  fun i => dot w (rightAct x (imag3 (localBasis i)))+
    dot p (rightAct u (imag3 (localBasis i)))

def mixedHamiltonianExtension {k : ℕ} (hk : 2≤k) (F : SphereMetric (QIndex k))
    (x p : Vec (QIndex k)) : ℝ :=
  roundLength p*phiFromSupport hk F ((roundLength p)⁻¹ • momentCoordinates x p)

theorem scalarMomentCoordinate (v : Q4) (i : Fin 3) :
    Q4.ip v (imag3 (localBasis i))=imagCoordinates v i := by
  fin_cases i <;> simp [Q4.ip,imag3,localBasis,imagCoordinates]

theorem momentCoordinatesDirectionalDerivative {k : ℕ}
    (x p u w : Vec (QIndex k)) :
    HasDerivAt (fun t : ℝ => momentCoordinates (x+t • u) (p+t • w))
      (momentDirectionalRate x p u w) 0 := by
  apply hasDerivAt_pi.2
  intro i
  have hd := qMomentDirectionalDerivative x p u w (imag3 (localBasis i))
  simpa only [scalarMomentCoordinate,momentCoordinates,momentDirectionalRate] using hd

theorem momentCoordinatesScale (v : Q4) (a : ℝ) :
    imagCoordinates (Q4.scale a v)=a • imagCoordinates v := by
  funext i
  fin_cases i <;> simp [imagCoordinates,Q4.scale]

theorem mixedHamiltonianExtensionActual {k : ℕ} (hk : 2≤k)
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (x p : Vec (QIndex k)) (hx : OnSphere x) (hp : Tangent x p) (hpn : p≠0) :
    mixedHamiltonianExtension hk F x p=support F.F x p := by
  unfold mixedHamiltonianExtension
  rw [actualMixedSupportGeneral hk F hF x p hx hp hpn,momentCoordinates,momentCoordinatesScale]

/-- Exact derivative of the normalized moment vector V/R along
the ambient affine variation. -/
theorem normalizedMomentDirectionalDerivative {k : ℕ}
    (x p u w : Vec (QIndex k)) (hpn : p≠0) :
    HasDerivAt
      (fun t : ℝ => (roundLength (p+t • w))⁻¹ •
        momentCoordinates (x+t • u) (p+t • w))
      ((roundLength p)⁻¹ • momentDirectionalRate x p u w -
        (((roundLength p)^2)⁻¹ * ((roundLength p)⁻¹*dot p w)) •
          momentCoordinates x p) 0 := by
  have hR := roundLengthDirectionalDerivative p w hpn
  have hV := momentCoordinatesDirectionalDerivative x p u w
  have hR0 : roundLength (p+(0:ℝ) • w)≠0 := by
    simpa using ne_of_gt (roundLengthPositive p hpn)
  have hd := (hR.inv hR0).smul hV
  convert hd using 1
  simp only [Pi.inv_apply,zero_smul,add_zero,sub_eq_add_neg,neg_div,neg_smul]
  congr 1
  congr 1
  ring

/-- The mixed Hamiltonian differential is exactly
c dR + Dphi(dV), where c=phi-Dphi(V/R). -/
theorem mixedHamiltonianDirectionalDerivative {k : ℕ}
    (hk : 2≤k) (F : SphereMetric (QIndex k))
    (x p u w : Vec (QIndex k)) (hpn : p≠0)
    (hphi : DifferentiableAt ℝ (phiFromSupport hk F)
      ((roundLength p)⁻¹ • momentCoordinates x p)) :
    HasDerivAt (fun t : ℝ => mixedHamiltonianExtension hk F (x+t • u) (p+t • w))
      ((phiFromSupport hk F ((roundLength p)⁻¹ • momentCoordinates x p)-
        (fderiv ℝ (phiFromSupport hk F) ((roundLength p)⁻¹ • momentCoordinates x p))
          ((roundLength p)⁻¹ • momentCoordinates x p)) *
          ((roundLength p)⁻¹*dot p w) +
        (fderiv ℝ (phiFromSupport hk F) ((roundLength p)⁻¹ • momentCoordinates x p))
          (momentDirectionalRate x p u w)) 0 := by
  let R := roundLength p
  let V := momentCoordinates x p
  let W := momentDirectionalRate x p u w
  let A := fderiv ℝ (phiFromSupport hk F) (R⁻¹ • V)
  let dR := R⁻¹*dot p w
  have hR := roundLengthDirectionalDerivative p w hpn
  have hnormalized := normalizedMomentDirectionalDerivative x p u w hpn
  have hb : HasFDerivAt (phiFromSupport hk F) A ((roundLength (p+(0:ℝ) • w))⁻¹ • momentCoordinates (x+(0:ℝ) • u) (p+(0:ℝ) • w)) := by simpa [A,R,V] using hphi.hasFDerivAt
  have hP := hb.comp_hasDerivAt (0:ℝ) hnormalized
  have hd := hR.mul hP
  have hRne : R≠0 := ne_of_gt (roundLengthPositive p hpn)
  convert hd using 1
  simp only [Function.comp_apply,zero_smul,add_zero,map_sub,map_smul,smul_eq_mul]
  change (phiFromSupport hk F (R⁻¹ • V)-R⁻¹*A V)*dR+A W=
    dR*phiFromSupport hk F (R⁻¹ • V)+R*(R⁻¹*A W-((R^2)⁻¹*dR)*A V)
  field_simp [hRne]
  ring

theorem phiGradientPairing {k : ℕ} (hk : 2≤k)
    (F : SphereMetric (QIndex k)) (v z : Vec (Fin 3)) :
    fderiv ℝ (phiFromSupport hk F) v z=dot z (phiGrad hk F v) := by
  rw [derivativeCoordinateExpansion]
  rfl

theorem phiCActualDerivative {k : ℕ} (hk : 2≤k)
    (F : SphereMetric (QIndex k)) (v : Vec (Fin 3)) :
    phiC hk F v=phiFromSupport hk F v-fderiv ℝ (phiFromSupport hk F) v v := by
  unfold phiC
  rw [phiGradientPairing hk F v v]

theorem dotMomentDirectionalRate {k : ℕ}
    (x p u w : Vec (QIndex k)) (z : Vec (Fin 3)) :
    dot (momentDirectionalRate x p u w) z =
      dot w (rightAct x (imag3 z))+dot p (rightAct u (imag3 z)) := by
  have he : ∀ i : Fin 3,
      momentDirectionalRate x p u w i =
        imagCoordinates (Q4.add (qHerm (fromReal x) (fromReal w))
          (qHerm (fromReal u) (fromReal p))) i := by
    intro i
    unfold momentDirectionalRate
    rw [←qMomentPairingActual,←qMomentPairingActual]
    fin_cases i <;> simp [Q4.ip,Q4.add,imag3,localBasis,imagCoordinates]
  have hV : momentDirectionalRate x p u w =
      imagCoordinates (Q4.add (qHerm (fromReal x) (fromReal w))
        (qHerm (fromReal u) (fromReal p))) := funext he
  rw [hV,←qMomentPairingActual,←qMomentPairingActual]
  simp [dot,imagCoordinates,imag3,Q4.add,Q4.ip,Fin.sum_univ_succ]
  ring

/-- The actual extension differential equals the symplectic pairing
with the explicit mixed Hamiltonian vector field, on every
admissible cotangent variation. -/
theorem actualMixedHamiltonianOmegaDifferential {k : ℕ}
    (hk : 2≤k) (F : SphereMetric (QIndex k))
    (x p u w : Vec (QIndex k)) (hpn : p≠0)
    (hvar : CotangentVariation x p u w)
    (hphi : DifferentiableAt ℝ (phiFromSupport hk F)
      ((roundLength p)⁻¹ • momentCoordinates x p)) :
    let v := (roundLength p)⁻¹ • momentCoordinates x p
    let c := phiC hk F v
    let ζ := imag3 (phiGrad hk F v)
    HasDerivAt (fun t : ℝ => mixedHamiltonianExtension hk F (x+t • u) (p+t • w))
      (canonicalOmega ((c/roundLength p) • p+rightAct x ζ)
        ((-c*roundLength p) • x+rightAct p ζ) u w) 0 := by
  dsimp only
  have hd := mixedHamiltonianDirectionalDerivative hk F x p u w hpn hphi
  rw [mixedHamiltonianOmegaActual _ _ _ _ _ _ (by rfl) hvar,
    phiCActualDerivative]
  rw [phiGradientPairing hk F _ (momentDirectionalRate x p u w),
    dotMomentDirectionalRate]
    at hd
  convert hd using 1; ring

end
end HomogeneousRanders
