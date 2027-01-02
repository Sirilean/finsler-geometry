import HomogeneousRanders.Analytic

/-!
# Linear-map inverse calculation behind equations (4.2)--(4.4)

The actual positivity and normal-Legendre identification in the paper
will establish the premises for this algebraic lemma; the lemma itself
neither assumes nor concludes scalar flag curvature.
-/
namespace HomogeneousRanders
set_option autoImplicit false

section Linear
variable {E V : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup V] [Module ℝ V]

def blockHessian (c : ℝ) (L : E →ₗ[ℝ] V) (Lt : V →ₗ[ℝ] E)
    (Q : V →ₗ[ℝ] V) (x : E) : E :=
  c • x + Lt (Q (L x))

noncomputable def candidateInverse (c : ℝ) (L : E →ₗ[ℝ] V) (Lt : V →ₗ[ℝ] E)
    (D : V →ₗ[ℝ] V) (x : E) : E :=
  c⁻¹ • x + Lt (D (L x))

/-- Exact rectangular-operator multiplication, without assuming that Q
is invertible. The only algebraic input is the small V-operator residual. -/
theorem inverseBlockApply (c : ℝ) (hc : c ≠ 0)
    (L : E →ₗ[ℝ] V) (Lt : V →ₗ[ℝ] E)
    (Q D : V →ₗ[ℝ] V)
    (hD : ∀ z, c • D z+c⁻¹ • Q z+Q (L (Lt (D z)))=0)
    (x : E) :
    blockHessian c L Lt Q (candidateInverse c L Lt D x)=x := by
  calc
    _ = (c*c⁻¹) • x +
        Lt (c • D (L x)+c⁻¹ • Q (L x)+Q (L (Lt (D (L x))))) := by
      simp only [blockHessian,candidateInverse,map_add,map_smul,smul_add,smul_smul]
      abel
    _ = x := by rw [hD, map_zero, add_zero, mul_inv_cancel₀ hc, one_smul]

/-- In scalar case, the inverse correction and radial eigenvector
give the exact operator identity after applying the residual to z.
It is used before proving global radiality. -/
theorem scalarResidualOnEigen (c d m : ℝ)
    (L : E →ₗ[ℝ] V) (Lt : V →ₗ[ℝ] E) (Q : V →ₗ[ℝ] V)
    (z : V) (hM : L (Lt z)=m • z)
    (hD : c • (d • z)+c⁻¹ • Q z+Q (L (Lt (d • z)))=0) :
    (c*d) • z+(c⁻¹+d*m) • Q z=0 := by
  simp only [map_smul,hM,smul_smul] at hD
  rw [add_smul]
  simpa only [add_assoc] using hD

/-- A scalar congruence by a nonzero scalar-times-isometry yields
a scalar quadratic form. This entry algebra is the exact scaling
used after quaternionic conjugation, not a claim about Gram evolution. -/
theorem scalarCongruenceCancel (b α x y : ℝ) (hb : b ≠ 0)
    (h : b^2*x=α*(b^2*y)) : x=α*y := by
  have hx : b^2*(x-α*y)=0 := by
    calc
      _=b^2*x-α*(b^2*y) := by ring
      _=0 := by rw [h,sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (pow_ne_zero 2 hb))

end Linear
end HomogeneousRanders
