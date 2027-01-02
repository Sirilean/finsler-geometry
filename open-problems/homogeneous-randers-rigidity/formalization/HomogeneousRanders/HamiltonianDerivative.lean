import Mathlib.Analysis.SpecialFunctions.Sqrt
import HomogeneousRanders.CotangentHamiltonian

/-!
# Differential of the actual round norm and quaternionic momentum

Both differential identities are computed on the original ambient
cotangent coordinates. They enter dH=c dR+<grad phi,dV> and hence
the canonical mixed Hamiltonian equations.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators

theorem qMomentPairingComponent (a b ζ : Q4) :
    Q4.ip (Q4.mul (Q4.conj a) b) ζ=Q4.ip b (Q4.mul a ζ) := by
  simp only [Q4.mul,Q4.conj,Q4.ip]
  ring

theorem qMomentPairingActual {k : ℕ} (x p : Vec (QIndex k)) (ζ : Q4) :
    Q4.ip (qHerm (fromReal x) (fromReal p)) ζ=dot p (rightAct x ζ) := by
  rw [realQuaternionPairing]
  unfold rightAct
  rw [quaternionRealRoundTrip]
  unfold qHerm qSum Q4.ip
  simp only [Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact qMomentPairingComponent (fromReal x i) (fromReal p i) ζ

theorem affineDotDerivative {ι : Type*} [Fintype ι]
    (x p u w : Vec ι) :
    HasDerivAt (fun t : ℝ => dot (x+t • u) (p+t • w))
      (dot u p+dot x w) 0 := by
  have hfun : (fun t : ℝ => dot (x+t • u) (p+t • w)) =
      (fun t : ℝ => dot x p+t*(dot u p+dot x w)+t^2*dot u w) := by
    funext t
    simp only [dotAddLeft,dotAddRight,dotSmulLeft,dotSmulRight]
    ring
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ => t*(dot u p+dot x w)) (dot u p+dot x w) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).mul_const (dot u p+dot x w)
  have h2 := ((hasDerivAt_id (0:ℝ)).pow 2).mul_const (dot u w)
  have h := ((hasDerivAt_const (0:ℝ) (dot x p)).add h1).add h2
  simpa using h

theorem roundLengthDirectionalDerivative {ι : Type*} [Fintype ι]
    (p w : Vec ι) (hpn : p≠0) :
    HasDerivAt (fun t : ℝ => roundLength (p+t • w))
      ((roundLength p)⁻¹*dot p w) 0 := by
  have h := affineDotDerivative p p w w
  have hpos := roundDotSelfPositive p hpn
  have h0 : dot (p+(0:ℝ) • w) (p+(0:ℝ) • w)≠0 := by
    simpa using ne_of_gt hpos
  have hd := h.sqrt h0
  have hsym := dotSwapActual w p
  have hR := roundLengthPositive p hpn
  convert hd using 1
  · simp only [zero_smul,add_zero]
    rw [hsym]
    change (Real.sqrt (dot p p))⁻¹*dot p w=_
    field_simp [show Real.sqrt (dot p p)≠0 from ne_of_gt hR]
    ring

theorem rightActAddActual {k : ℕ} (x y : Vec (QIndex k)) (ζ : Q4) :
    rightAct (x+y) ζ=rightAct x ζ+rightAct y ζ := by
  unfold rightAct
  rw [fromRealAdd,←toRealAdd]
  congr 1
  funext i
  apply Q4.extCoordinates <;> simp [qVecAdd,Q4.mul,Q4.add] <;> ring

theorem rightActScaleActual {k : ℕ} (x : Vec (QIndex k)) (ζ : Q4) (a : ℝ) :
    rightAct (a • x) ζ=a • rightAct x ζ := by
  unfold rightAct
  rw [fromRealScale,←toRealScale]
  congr 1
  funext i
  apply Q4.extCoordinates <;> simp [qVecScale,Q4.mul,Q4.scale] <;> ring

/-- Differential of the true moment function under an ambient
affine variation. The moment function itself is x* p. -/
theorem qMomentDirectionalDerivative {k : ℕ}
    (x p u w : Vec (QIndex k)) (ζ : Q4) :
    HasDerivAt
      (fun t : ℝ => Q4.ip
        (qHerm (fromReal (x+t • u)) (fromReal (p+t • w))) ζ)
      (dot w (rightAct x ζ)+dot p (rightAct u ζ)) 0 := by
  have hf : (fun t : ℝ => Q4.ip
        (qHerm (fromReal (x+t • u)) (fromReal (p+t • w))) ζ)=
      (fun t : ℝ => dot (p+t • w) (rightAct x ζ+t • rightAct u ζ)) := by
    funext t
    rw [qMomentPairingActual,rightActAddActual,rightActScaleActual]
  rw [hf]
  exact affineDotDerivative p (rightAct x ζ) w (rightAct u ζ)

end
end HomogeneousRanders
