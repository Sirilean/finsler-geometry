import Lean.Elab.Tactic.Omega
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Scalar and matrix-entry calculations in the paper

Source candidates only. No geometric claim is asserted as a theorem in
this file. Every result is an exact symbolic identity or inequality.
-/
namespace HomogeneousRanders
set_option autoImplicit false

/-- Section 3.2, equation (reciprocal-area quadratic determinant). -/
theorem areaDetIdentity (a b c d : ℝ) :
    4 * (a*d-b*c) - (a+d)^2 =
      (c-b)^2 - (a-d)^2 - (b+c)^2 := by
  ring

/-- Expansion of det(cos t I + sin t C); independent of trigonometry. -/
theorem detPencil (a b c d f g : ℝ) :
    (f+g*a)*(f+g*d)-(g*b)*(g*c) =
      f^2+(a+d)*f*g+(a*d-b*c)*g^2 := by
  ring

/-- The alternating column expression scales by the determinant of P. -/
theorem wronskianColumnIdentity
    (a b c d p q r s : ℝ) :
    (a*p+b*r)*q+(c*p+d*r)*s
      -p*(a*q+b*s)-r*(c*q+d*s) =
    (c-b)*(p*s-q*r) := by
  ring

/-- A positive quadratic determinant forces nonzero alternating part. -/
theorem skewNonzeroOfPosDet (a b c d : ℝ)
    (h : 0 < 4*(a*d-b*c)-(a+d)^2) : c-b ≠ 0 := by
  intro hz
  have hI := areaDetIdentity a b c d
  rw [hz] at hI
  nlinarith [sq_nonneg (a-d), sq_nonneg (b+c)]

/-- Determinant bound underlying the reciprocal-area lower estimate. -/
theorem areaDetBound (a b c d : ℝ) :
    4 * ((a*d-b*c)-(a+d)^2/4) ≤ (c-b)^2 := by
  nlinarith [areaDetIdentity a b c d, sq_nonneg (a-d), sq_nonneg (b+c)]

/-- Arithmetic--geometric mean for two positive Hessian eigenvalues. -/
theorem sqrtMulLeMean (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a*b) ≤ (a+b)/2 := by
  have hs := Real.sq_sqrt (mul_nonneg ha hb)
  have hmean : 0 ≤ (a+b)/2 := by linarith
  by_contra! h
  have hp : 0 < (Real.sqrt (a*b)-(a+b)/2) *
      (Real.sqrt (a*b)+(a+b)/2) := by
    apply mul_pos
    · linarith
    · linarith
  nlinarith [sq_nonneg (a-b)]

/-- Equality in the positive two-eigenvalue inequality. -/
theorem sqrtMulEqMeanForcesEq (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : Real.sqrt (a*b) = (a+b)/2) : a=b := by
  have hs := Real.sq_sqrt (mul_nonneg ha hb)
  rw [he] at hs
  have hzero : (a-b)*(a-b)=0 := by nlinarith
  rcases mul_eq_zero.mp hzero with h | h <;> linarith

/-- The critical-point sum belongs to 2ℤ and lies strictly between 0 and 4. -/
theorem criticalSum (a b : ℝ) (j : ℤ) (ha : 0<a) (hb : 0<b)
    (ha2 : a<2) (hb2 : b<2) (hj : a+b=2*(j:ℝ)) : a+b=2 := by
  have hjp : (0:ℝ)<(j:ℝ) := by linarith
  have hjq : (j:ℝ)<2 := by linarith
  have h1 : (0:ℤ)<j := by exact_mod_cast hjp
  have h2 : j<2 := by exact_mod_cast hjq
  have h3 : j=1 := by omega
  rw [h3] at hj
  norm_num at hj
  exact hj

/-- Eliminating the real longitude increment from the two exact averages. -/
theorem meanFromLongitude (δ I a b : ℝ)
    (hδ : δ ≠ 0) (h1 : δ * (4*Real.pi) = -4*Real.pi^2*(a-b))
    (h2 : δ*I = -2*Real.pi^2*(a^2-b^2)) :
    I=(4*Real.pi)*(a+b)/2 := by
  have h3 : δ*(I-(4*Real.pi)*(a+b)/2)=0 := by
    calc
      _ = δ*I-(δ*(4*Real.pi))*(a+b)/2 := by ring
      _ = 0 := by rw [h1,h2]; ring
  rcases mul_eq_zero.mp h3 with hz | hz
  · exact (hδ hz).elim
  · linarith

/-- Scalar phase reparametrization: the cancellation of the radial factor. -/
theorem phaseCancellation (ρ θ' d : ℝ) (hρ : ρ ≠ 0)
    (hθ : ρ^2*θ'=1) : θ'/d=1/(ρ^2*d) := by
  by_cases hd : d=0
  · simp [hd]
  · have hθeq : θ'=1/ρ^2 := by
      apply (eq_div_iff (pow_ne_zero 2 hρ)).2
      simpa only [mul_comm] using hθ
    rw [hθeq]
    field_simp [hd,hρ]

/-- Reduced algebra of the translated round unit ball. -/
theorem navigationQuadratic («λ» f w2 wy y2 : ℝ)
    («hλ» : «λ»=1-w2) :
    y2-2*f*wy+f^2*w2=f^2 ↔ «λ»*f^2+2*wy*f-y2=0 := by
  rw [«hλ»]
  constructor <;> intro h <;> nlinarith

/-- Multiplication of the usual positive quadratic root, with exact square relation. -/
theorem navigationRoot («λ» y2 wy s : ℝ) («hλ» : «λ» ≠ 0)
    (hs : s^2=«λ»*y2+wy^2) :
    «λ»*((s-wy)/«λ»)^2+2*wy*((s-wy)/«λ»)-y2=0 := by
  field_simp [«hλ»]
  nlinarith [hs]

/-- Gram matrix of a sine-scaled moving orthogonal frame: its skew
Wronskian factor is exactly the product of the two scalar amplitudes. -/
theorem scaledWronskianScalar
    (a a' x y dx dy : ℝ) :
    (a'*x+a*dx)*(a*y)-(a*x)*(a'*y+a*dy)
      =a^2*(dx*y-x*dy) := by ring

/-- Cross-multiplying radial/tangential inverse-Hessian eigenvalues. -/
theorem radialCross (c r s z : ℝ) :
    s*(c+z)-z*(c+(1-r^2)*s)=c*(s-z)+r^2*z*s := by ring

theorem radialODEExpansion (ψ ψ' ψ'' r z : ℝ)
    (hz : r*z=ψ') :
    (ψ-r*ψ')*(ψ''-z)+r^2*z*ψ'' =
      ψ*ψ''+ψ'^2-ψ*z := by
  calc
    _ = ψ*ψ''-ψ*z+r*ψ'*z+r*ψ''*(r*z-ψ') := by ring
    _ = _ := by rw [← hz]; ring

/-- The explicit radial support profile has the asserted derivatives. -/
theorem profileC (a τ ψ ψ' r : ℝ) (hψ : ψ ≠ 0)
    (h1 : ψ^2=a+τ*r^2) (h2 : ψ*ψ'=τ*r) :
    ψ-r*ψ'=a/ψ := by
  apply (eq_div_iff hψ).2
  calc
    (ψ-r*ψ')*ψ=ψ^2-r*(ψ*ψ') := by ring
    _=a := by rw [h1,h2]; ring

/-- The Gram comparison reads the curvature coefficient without numerical sampling. -/
theorem mixedTraceFactor (φ c μ r X D : ℝ) (hφ : φ ≠ 0)
    (hc : c ≠ 0) (hμ : μ ≠ 0)
    (hμ2 : μ^2=c^2*(1-r^2))
    (h : -μ^2*X/(3*φ*c)=μ^4*D/φ) :
    X= -3*c^3*(1-r^2)*D := by
  have hden : (3:ℝ)*φ*c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hφ) hc
  have h' : -μ^2*X/(3*φ*c)=(3*c*μ^4*D)/(3*φ*c) := by
    rw [h]
    field_simp [hφ,hc]
  have he := congrArg (fun z : ℝ => z*(3*φ*c)) h'
  dsimp only at he
  rw [div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden] at he
  have hv : μ^2 * (X+3*c^3*(1-r^2)*D)=0 := by
    calc
      _ = μ^2*X+3*c*μ^2*(c^2*(1-r^2))*D := by ring
      _ = μ^2*X+3*c*μ^4*D := by rw [← hμ2]; ring
      _ = 0 := by linarith
  have hz : X+3*c^3*(1-r^2)*D=0 :=
    (mul_eq_zero.mp hv).resolve_left (pow_ne_zero 2 hμ)
  linarith

/-- Fourth-order coefficient of the normalized Gram expression.
The identity is in the scalar coefficients of formal Taylor terms. -/
theorem gramFourthCoefficient (c d r : ℝ) :
    -c^2/3+c^3*d*(1-r^2)=
      -(c^2*(1-3*c*d*(1-r^2)))/3 := by ring

/-- Difference between the endpoint values of the tested curvature. -/
theorem testedEndpointDifference (a τ : ℝ) (hn : a+τ ≠ 0) :
    a*(1+3*τ/(a+τ))-a^2/(a+τ)=4*a*τ/(a+τ) := by
  field_simp [hn]; ring

theorem testedEndpointRigidity (a τ : ℝ) (ha : 0<a) (hτ : 0<a+τ)
    (h : a*(1+3*τ/(a+τ))=a^2/(a+τ)) : τ=0 := by
  have hd := testedEndpointDifference a τ (ne_of_gt hτ)
  rw [h,sub_self] at hd
  have hp : 4*a*τ=0 := by
    have hx : 4*a*τ/(a+τ)=0 := hd.symm
    calc
      4*a*τ=0*(a+τ) := (div_eq_iff (ne_of_gt hτ)).mp hx
      _=0 := zero_mul _
  rcases mul_eq_zero.mp hp with h0 | h0
  · nlinarith
  · exact h0

end HomogeneousRanders
