import HomogeneousRanders.HamiltonianDerivative

/-!
# Quaternionic Hamiltonian phase calculation

We differentiate the actual finite coordinates, so Q4 is not endowed
with an unverified normed algebra instance. The conserved momentum
magnitude and commutator identity follow directly from the canonical
Hamiltonian ODE once that ODE is established for the true support.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators

def HasQDerivAt (q : ℝ → Q4) (a : Q4) (t : ℝ) : Prop :=
  HasDerivAt (fun s => (q s).r) a.r t ∧
  HasDerivAt (fun s => (q s).i) a.i t ∧
  HasDerivAt (fun s => (q s).j) a.j t ∧
  HasDerivAt (fun s => (q s).k) a.k t

theorem qDerivativeConj (q : ℝ → Q4) (a : Q4) (t : ℝ)
    (h : HasQDerivAt q a t) :
    HasQDerivAt (fun s => Q4.conj (q s)) (Q4.conj a) t :=
  ⟨h.1,h.2.1.neg,h.2.2.1.neg,h.2.2.2.neg⟩

theorem qDerivativeMul (q r : ℝ → Q4) (a b : Q4) (t : ℝ)
    (hq : HasQDerivAt q a t) (hr : HasQDerivAt r b t) :
    HasQDerivAt (fun s => Q4.mul (q s) (r s))
      (Q4.add (Q4.mul a (r t)) (Q4.mul (q t) b)) t := by
  rcases hq with ⟨h0,h1,h2,h3⟩
  rcases hr with ⟨k0,k1,k2,k3⟩
  constructor
  · have h := (((h0.mul k0).sub (h1.mul k1)).sub (h2.mul k2)).sub (h3.mul k3)
    convert h using 1; simp only [Q4.mul,Q4.add]; ring
  constructor
  · have h := (((h0.mul k1).add (h1.mul k0)).add (h2.mul k3)).sub (h3.mul k2)
    convert h using 1; simp only [Q4.mul,Q4.add]; ring
  constructor
  · have h := (((h0.mul k2).sub (h1.mul k3)).add (h2.mul k0)).add (h3.mul k1)
    convert h using 1; simp only [Q4.mul,Q4.add]; ring
  · have h := (((h0.mul k3).add (h1.mul k2)).sub (h2.mul k1)).add (h3.mul k0)
    convert h using 1; simp only [Q4.mul,Q4.add]; ring

theorem qDerivativeNormSquare (q : ℝ → Q4) (a : Q4) (t : ℝ)
    (hq : HasQDerivAt q a t) :
    HasDerivAt (fun s => Q4.sqNorm (q s)) (2*Q4.ip (q t) a) t := by
  rcases hq with ⟨h0,h1,h2,h3⟩
  have h := (((h0.mul h0).add (h1.mul h1)).add (h2.mul h2)).add (h3.mul h3)
  convert h using 1; simp only [Q4.ip]; ring

theorem qPhaseNormConserved (q ζ : ℝ → Q4)
    (hζ : ∀ t, Q4.Imaginary (ζ t))
    (hq : ∀ t, HasQDerivAt q (Q4.mul (q t) (ζ t)) t) :
    ∀ t, Q4.sqNorm (q t)=Q4.sqNorm (q 0) := by
  have h : ∀ t, HasDerivAt (fun s => Q4.sqNorm (q s)) 0 t := by
    intro t
    have hd := qDerivativeNormSquare q _ t (hq t)
    have hzero : 2*Q4.ip (q t) (Q4.mul (q t) (ζ t))=0 := by
      have hzr : (ζ t).r=0 := hζ t
      simp only [Q4.ip,Q4.mul,hzr]
      ring
    simpa only [hzero] using hd
  intro t
  exact zeroDerivativeGlobal _ h t 0

theorem qMomentNormConserved (V ζ : ℝ → Q4)
    (hV : ∀ t, HasQDerivAt V (Q4.sub (Q4.mul (V t) (ζ t))
      (Q4.mul (ζ t) (V t))) t) :
    ∀ t, Q4.sqNorm (V t)=Q4.sqNorm (V 0) := by
  have h : ∀ t, HasDerivAt (fun s => Q4.sqNorm (V s)) 0 t := by
    intro t
    have hd := qDerivativeNormSquare V _ t (hV t)
    have hzero : 2*Q4.ip (V t)
        (Q4.sub (Q4.mul (V t) (ζ t)) (Q4.mul (ζ t) (V t)))=0 := by
      simp only [Q4.ip,Q4.mul,Q4.sub,Q4.add,Q4.neg]
      ring
    simpa only [hzero] using hd
  intro t
  exact zeroDerivativeGlobal _ h t 0

theorem qConjugatePhaseDerivative (q ζ : ℝ → Q4) (t : ℝ)
    (hζ : Q4.Imaginary (ζ t))
    (hq : HasQDerivAt q (Q4.mul (q t) (ζ t)) t) :
    HasQDerivAt (fun s => Q4.conj (q s))
      (Q4.neg (Q4.mul (ζ t) (Q4.conj (q t)))) t := by
  have h := qDerivativeConj q _ t hq
  have he : Q4.conj (Q4.mul (q t) (ζ t))=
      Q4.neg (Q4.mul (ζ t) (Q4.conj (q t))) := by
    have hz : (ζ t).r=0 := hζ
    apply Q4.extCoordinates <;> simp [Q4.conj,Q4.mul,Q4.neg,hz] <;> ring
  rwa [he] at h

/-- Removing the evolving unit right phase from each actual quaternion
coordinate cancels the right multiplication term exactly. -/
theorem qPhaseCancellation (x p q ζ : ℝ → Q4) (c : ℝ) (t : ℝ)
    (hζ : Q4.Imaginary (ζ t))
    (hx : HasQDerivAt x (Q4.add (Q4.scale c (p t)) (Q4.mul (x t) (ζ t))) t)
    (hq : HasQDerivAt q (Q4.mul (q t) (ζ t)) t) :
    HasQDerivAt (fun s => Q4.mul (x s) (Q4.conj (q s)))
      (Q4.scale c (Q4.mul (p t) (Q4.conj (q t)))) t := by
  have hd := qDerivativeMul x (fun s => Q4.conj (q s)) _ _ t hx
    (qConjugatePhaseDerivative q ζ t hζ hq)
  have he : Q4.add
      (Q4.mul (Q4.add (Q4.scale c (p t)) (Q4.mul (x t) (ζ t))) (Q4.conj (q t)))
      (Q4.mul (x t) (Q4.neg (Q4.mul (ζ t) (Q4.conj (q t)))))=
      Q4.scale c (Q4.mul (p t) (Q4.conj (q t))) := by
    apply Q4.extCoordinates <;> simp [Q4.add,Q4.mul,Q4.scale,Q4.neg,Q4.conj] <;> ring
  rwa [he] at hd

/-- The quaternion moment identity in the ODE: the round terms cancel
because x*x=1 and p*p=R², leaving exactly the commutator. -/
theorem qMomentCommutatorAlgebra (V ζ A B : Q4) (c R : ℝ)
    (hA : A=Q4.scale (R^2) Q4.one) (hB : B=Q4.one)
    (hR : R≠0) (hζ : Q4.Imaginary ζ) :
    Q4.add
      (Q4.add (Q4.scale (c/R) A) (Q4.mul (Q4.conj ζ) V))
      (Q4.add (Q4.scale (-c*R) B) (Q4.mul V ζ)) =
      Q4.sub (Q4.mul V ζ) (Q4.mul ζ V) := by
  rw [hA,hB]
  have hz : ζ.r=0 := hζ
  have hc : c/R * R^2 = c*R := by rw [sq,←mul_assoc,div_mul_cancel₀ c hR]
  apply Q4.extCoordinates <;> simp [Q4.add,Q4.scale,Q4.one,Q4.mul,Q4.conj,Q4.sub,Q4.neg,hz,hc] <;>
    ring

end
end HomogeneousRanders
