import HomogeneousRanders.Algebra

/-!
# Algebraic part of the round Clifford--Wolf quotient argument

No assumption of isometric transitivity is concluded from symbolic
identities. The geometry remains a separate target.
-/
namespace HomogeneousRanders
set_option autoImplicit false

/-- Two anticommuting elements imply that their product commutes
with a third element anticommuting with both. -/
theorem anticommuteProductCommutes {A : Type*} [Ring A]
    (u v w : A) (hu : w*u= -(u*w)) (hv : w*v= -(v*w)) :
    w*(u*v)=(u*v)*w := by
  calc
    w*(u*v)=(w*u)*v := by rw [mul_assoc]
    _=-(u*w)*v := by rw [hu]
    _=-(u*(w*v)) := by noncomm_ring
    _=-(u*(-(v*w))) := by rw [hv]
    _=(u*v)*w := by noncomm_ring

/-- Quaternionic squares and their product give all three anticommuting
imaginary unit relations. -/
theorem thirdImaginarySquare {A : Type*} [Ring A]
    (u v : A) (hu : u*u= -(1:A)) (hv : v*v= -(1:A))
    (hc : v*u= -(u*v)) :
    (u*v)*(u*v)= -(1:A) := by
  calc
    (u*v)*(u*v)=u*(v*u)*v := by noncomm_ring
    _=u*(-(u*v))*v := by rw [hc]
    _= -(u*u*(v*v)) := by noncomm_ring
    _= -(1:A) := by rw [hu,hv]; simp

theorem thirdAnticommutesLeft {A : Type*} [Ring A]
    (u v : A) (hc : v*u= -(u*v)) :
    (u*v)*u= -(u*(u*v)) := by
  calc
    (u*v)*u=u*(v*u) := by rw [mul_assoc]
    _=u*(-(u*v)) := by rw [hc]
    _= -(u*(u*v)) := by noncomm_ring

theorem thirdAnticommutesRight {A : Type*} [Ring A]
    (u v : A) (hc : v*u= -(u*v)) :
    v*(u*v)= -((u*v)*v) := by
  calc
    v*(u*v)=(v*u)*v := by rw [mul_assoc]
    _=-(u*v)*v := by rw [hc]
    _= -((u*v)*v) := by noncomm_ring

/-- The two possible non-Randers scalar displacement constraints cannot
both hold for a nonzero wind and positive displacement. -/
theorem cwSwappedPhaseImpossible (b s t : ℝ)
    (hb : 0<b) (hs : 0<s) (ht : 0<t)
    (h1 : (1+b)*s=(1-b)*t)
    (h2 : (1-b)*s=(1+b)*t) : False := by
  have h : 0 < b*(s+t) := mul_pos hb (by linarith)
  nlinarith [h1,h2]

theorem cwUnswappedPhaseBounds (b s t : ℝ)
    (hb : 0<b) (hb1 : b<1)
    (hs : 0<s) (ht : 0<t)
    (hsπ : s<Real.pi) (htπ : t<Real.pi) :
    0 < (1-b)*(s+t) ∧ (1-b)*(s+t)<2*Real.pi := by
  constructor
  · exact mul_pos (by linarith) (by linarith)
  · have h : 0 < b*(s+t) := mul_pos hb (by linarith)
    nlinarith

end HomogeneousRanders
