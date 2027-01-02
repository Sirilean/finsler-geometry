import HomogeneousRanders.RoundOrthogonalAction

/-!
# Ambient canonical cotangent equations

The sphere cotangent state and its tangent constraints are explicit.
The equations for the round Hamiltonian and right-multiplication
momentum are established by evaluating the canonical symplectic
pairing on every admissible tangent variation.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators

def CotangentState {ι : Type*} [Fintype ι] (x p : Vec ι) : Prop :=
  OnSphere x ∧ Tangent x p

def CotangentVariation {ι : Type*} [Fintype ι]
    (x p u w : Vec ι) : Prop :=
  dot x u=0 ∧ dot x w+dot p u=0

def canonicalOmega {ι : Type*} [Fintype ι]
    (u w a b : Vec ι) : ℝ :=
  dot u b-dot w a

theorem qRightSkewPairing (a b ζ : Q4) (hζ : Q4.Imaginary ζ) :
    Q4.ip (Q4.mul a ζ) b = -Q4.ip a (Q4.mul b ζ) := by
  have hz : ζ.r=0 := hζ
  simp only [Q4.ip,Q4.mul,hz]
  ring

theorem realQuaternionPairing {k : ℕ} (x y : Vec (QIndex k)) :
    dot x y=∑ i : Fin k, Q4.ip (fromReal x i) (fromReal y i) := by
  unfold dot
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Fin.sum_univ_succ,Q4.ip,fromReal,add_assoc]

theorem rightActSkewActual {k : ℕ} (x y : Vec (QIndex k))
    (ζ : Q4) (hζ : Q4.Imaginary ζ) :
    dot (rightAct x ζ) y= -dot x (rightAct y ζ) := by
  rw [realQuaternionPairing,realQuaternionPairing]
  unfold rightAct
  simp only [quaternionRealRoundTrip]
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact qRightSkewPairing _ _ _ hζ

/-- The round Hamiltonian vector field is tangent to the actual
cotangent constraints. Its momentum magnitude is nonzero. -/
theorem roundHamiltonianTangent {ι : Type*} [Fintype ι]
    (x p : Vec ι) (hx : OnSphere x) (hp : Tangent x p) (hpn : p≠0) :
    CotangentVariation x p ((roundLength p)⁻¹ • p) (-(roundLength p) • x) := by
  have hR := roundLengthPositive p hpn
  have hR2 : (roundLength p)^2=dot p p := Real.sq_sqrt (roundDotSelfNonneg p)
  constructor
  · rw [dotSmulRight,show dot x p=0 from hp,mul_zero]
  · rw [dotSmulRight,dotSmulRight,show dot x x=1 from hx]
    field_simp [ne_of_gt hR]
    nlinarith

theorem roundHamiltonianOmega {ι : Type*} [Fintype ι]
    (x p u w : Vec ι) (h : CotangentVariation x p u w) :
    canonicalOmega ((roundLength p)⁻¹ • p) (-(roundLength p) • x) u w=
      (roundLength p)⁻¹*dot p w := by
  unfold canonicalOmega
  rw [dotSmulLeft,dotSmulLeft,h.1,mul_zero,sub_zero]

theorem rightHamiltonianTangent {k : ℕ}
    (x p : Vec (QIndex k)) (ζ : Q4) (hζ : Q4.Imaginary ζ) :
    CotangentVariation x p (rightAct x ζ) (rightAct p ζ) := by
  have hxx := rightActSkewActual x x ζ hζ
  have hxp := rightActSkewActual x p ζ hζ
  rw [dotSwapActual (rightAct x ζ) x] at hxx
  rw [dotSwapActual (rightAct x ζ) p] at hxp
  exact ⟨by linarith,by linarith⟩

/-- Cotangent lift of right multiplication gives the differential of
the momentum pairing <p,xζ> with precisely the canonical sign. -/
theorem rightHamiltonianOmega {k : ℕ}
    (x p u w : Vec (QIndex k)) (ζ : Q4) (hζ : Q4.Imaginary ζ) :
    canonicalOmega (rightAct x ζ) (rightAct p ζ) u w=
      dot w (rightAct x ζ)+dot p (rightAct u ζ) := by
  unfold canonicalOmega
  rw [dotSwapActual (rightAct x ζ) w,rightActSkewActual p u ζ hζ]
  ring

/-- Nondegeneracy on the actual constrained cotangent tangent space.
The two testing variations are chosen from the original state. -/
theorem constrainedOmegaNondegenerate {ι : Type*} [Fintype ι]
    (x p a b : Vec ι) (hx : OnSphere x)
    (hab : CotangentVariation x p a b)
    (hzero : ∀ u w, CotangentVariation x p u w →
      canonicalOmega a b u w=0) :
    a=0 ∧ b=0 := by
  have hfirst : CotangentVariation x p 0 a := by
    constructor
    · simp [dot]
    · simp [dot] at hab ⊢
      exact hab.1
  have haa := hzero 0 a hfirst
  have ha0 : a=0 := roundDotSelfZero a (by simpa [canonicalOmega,dot] using haa)
  have hxb : dot x b=0 := by
    rw [ha0] at hab
    simpa [dot] using hab.2
  let w := -(dot p b) • x
  have htest : CotangentVariation x p b w := by
    constructor
    · exact hxb
    · unfold w
      rw [dotSmulRight,show dot x x=1 from hx]
      ring
  have hbb := hzero b w htest
  rw [ha0] at hbb
  have hb0 : b=0 := roundDotSelfZero b (by simpa [canonicalOmega,dot] using hbb)
  exact ⟨ha0,hb0⟩

/-- Canonical linear combination in equation (4.8), with the actual
momentum differential as its evaluation on each tangent test. -/
theorem mixedHamiltonianOmegaActual {k : ℕ}
    (x p u w : Vec (QIndex k)) (c : ℝ) (ζ : Q4)
    (hζ : Q4.Imaginary ζ) (hvar : CotangentVariation x p u w) :
    canonicalOmega
      ((c/roundLength p) • p+rightAct x ζ)
      ((-c*roundLength p) • x+rightAct p ζ) u w =
    c*(roundLength p)⁻¹*dot p w+dot w (rightAct x ζ)+dot p (rightAct u ζ) := by
  unfold canonicalOmega
  rw [dotAddLeft,dotAddLeft,dotSmulLeft,dotSmulLeft,hvar.1,mul_zero,
    dotSwapActual (rightAct x ζ) w,rightActSkewActual p u ζ hζ]
  rw [div_eq_mul_inv]
  ring

end
end HomogeneousRanders
