import HomogeneousRanders.MixedKillingGram

/-!
# Scalarity of the mixed correction from a genuine scalar Gram

Conjugation by the nonzero quaternion b is a scaled orthogonal map
on the three imaginary coordinates. Its surjectivity is proved
from its positive scaling. A scalar Gram therefore implies D=dI
as a three-by-three matrix, with no appeal to finite samples.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators

def mixedConjugation (b : Q4) (a : Vec (Fin 3)) : Vec (Fin 3) :=
  imagCoordinates (Q4.mul (Q4.mul (Q4.conj b) (imag3 a)) b)

theorem mixedConjugationImaginary (b : Q4) (a : Vec (Fin 3)) :
    Q4.Imaginary (Q4.mul (Q4.mul (Q4.conj b) (imag3 a)) b) := by
  exact Q4.conjugateImaginary b (imag3 a) (imag3Imaginary a)

theorem imaginaryPairingCoordinates (a b : Q4)
    (ha : Q4.Imaginary a) (hb : Q4.Imaginary b) :
    dot (imagCoordinates a) (imagCoordinates b)=Q4.ip a b := by
  simp [dot,imagCoordinates,Q4.ip,show a.r=0 from ha,show b.r=0 from hb,Fin.sum_univ_succ,add_assoc]

theorem mixedConjugationPairing (b : Q4) (a w : Vec (Fin 3)) :
    dot (mixedConjugation b a) (mixedConjugation b w)=
      (Q4.sqNorm b)^2*dot a w := by
  unfold mixedConjugation
  rw [imaginaryPairingCoordinates _ _ (mixedConjugationImaginary b a) (mixedConjugationImaginary b w)]
  rw [Q4.conjugateInner]
  simp [Q4.ip,imag3,dot,Fin.sum_univ_succ]
  left; ring

def mixedConjugationLinear (b : Q4) : Vec (Fin 3) →ₗ[ℝ] Vec (Fin 3) where
  toFun := mixedConjugation b
  map_add' := by
    intro a w
    funext i
    fin_cases i <;> simp [mixedConjugation,imagCoordinates,imag3,Q4.mul,Q4.conj] <;> ring
  map_smul' := by
    intro r a
    funext i
    fin_cases i <;> simp [mixedConjugation,imagCoordinates,imag3,Q4.mul,Q4.conj] <;> ring

theorem mixedConjugationSurjective (b : Q4) (hb : Q4.sqNorm b≠0) :
    Function.Surjective (mixedConjugation b) := by
  let L := mixedConjugationLinear b
  have hI : Function.Injective L := by
    intro a w h
    have he : mixedConjugation b a=mixedConjugation b w := h
    have h1 := mixedConjugationPairing b a a
    have h2 := mixedConjugationPairing b w w
    have h3 := mixedConjugationPairing b a w
    rw [he] at h1 h3
    have hh : dot a a=dot a w := mul_left_cancel₀ (pow_ne_zero 2 hb) (h1.symm.trans h3)
    have hh' : dot w w=dot a w := mul_left_cancel₀ (pow_ne_zero 2 hb) (h2.symm.trans h3)
    have hz : dot (a-w) (a-w)=0 := by
      rw [dotSubLeft,dotSubRight,dotSubRight,dotSwapActual w a,hh,hh']
      ring
    exact sub_eq_zero.mp (roundDotSelfZero _ hz)
  exact (LinearMap.injective_iff_surjective).mp hI

/-- Equality of pairings against all second vectors yields vector
equality by applying the pairing to their difference. -/
theorem dotPairingExtensional {ι : Type*} [Fintype ι] (u w : Vec ι)
    (h : ∀ z, dot u z=dot w z) : u=w := by
  have hz : dot (u-w) (u-w)=0 := by rw [dotSubLeft,h,sub_self]
  exact sub_eq_zero.mp (roundDotSelfZero _ hz)

theorem matrixScalarFromPairing {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (d : ℝ) (h : ∀ u w, dot (matrixAct D u) w=d*dot u w) :
    D=d • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have he : ∀ u, matrixAct D u=d • u := by
    intro u
    apply dotPairingExtensional
    intro w
    rw [h,dotSmulLeft]
  ext i j
  have h := congrFun (he (localBasis j)) i
  simp [matrixAct,localBasis,mul_ite,Matrix.one_apply] at h ⊢
  exact h

/-- The exact nonzero conjugation transfers a scalar Gram form to D. -/
theorem mixedDScalarFromConjugatedPairing (D : Matrix (Fin 3) (Fin 3) ℝ)
    (b : Q4) (d : ℝ) (hb : Q4.sqNorm b≠0)
    (h : ∀ u w : Vec (Fin 3),
      dot (matrixAct D (mixedConjugation b u)) (mixedConjugation b w)=d*dot u w) :
    D=(d/(Q4.sqNorm b)^2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  apply matrixScalarFromPairing
  intro u w
  obtain ⟨a,ha⟩ := mixedConjugationSurjective b hb u
  obtain ⟨z,hz⟩ := mixedConjugationSurjective b hb w
  rw [←ha,←hz,h,mixedConjugationPairing]
  field_simp [pow_ne_zero 2 hb]

/-- In the actual Gram identity, subtraction of its scalar round
part leaves a scalar conjugated form. -/
theorem mixedDScalarFromFullGram (D : Matrix (Fin 3) (Fin 3) ℝ)
    (b : Q4) (c g H : ℝ) (hb : Q4.sqNorm b≠0)
    (h : ∀ u w : Vec (Fin 3),
      H*g*dot u w=c⁻¹*Q4.sqNorm b*dot u w+
        dot (matrixAct D (mixedConjugation b u)) (mixedConjugation b w)) :
    ∃ d : ℝ, D=d • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  let d := H*g-c⁻¹*Q4.sqNorm b
  have h' : ∀ u w, dot (matrixAct D (mixedConjugation b u)) (mixedConjugation b w)=d*dot u w := by
    intro u w
    have he := h u w
    unfold d
    linear_combination -he
  exact ⟨d/(Q4.sqNorm b)^2,mixedDScalarFromConjugatedPairing D b d hb h'⟩

end
end HomogeneousRanders
