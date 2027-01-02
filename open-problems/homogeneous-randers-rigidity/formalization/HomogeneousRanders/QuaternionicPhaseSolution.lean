import HomogeneousRanders.QuaternionicFlow

/-!
# Explicit scalar rotation after removing the right phase

No ODE solution is stipulated. Each real coordinate of the phase
removed system solves the two-dimensional rotation equation; the
constant rotating coefficients give the exact solution. A positive
amplitude and a unit quaternion phase have the first zero pi/c.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem scalarRotationSolution (x p : ℝ → ℝ) (c : ℝ)
    (hx : ∀ t, HasDerivAt x (c*p t) t)
    (hp : ∀ t, HasDerivAt p (-c*x t) t) :
    ∀ t, x t=x 0*Real.cos (c*t)+p 0*Real.sin (c*t) := by
  let A := fun t => x t*Real.cos (c*t)-p t*Real.sin (c*t)
  let B := fun t => x t*Real.sin (c*t)+p t*Real.cos (c*t)
  have hsin : ∀ t, HasDerivAt (fun s : ℝ => Real.sin (c*s))
      (c*Real.cos (c*t)) t := by
    intro t
    have hc := (hasDerivAt_id t).const_mul c
    convert (Real.hasDerivAt_sin (c*t)).comp t hc using 1; ring
  have hcos : ∀ t, HasDerivAt (fun s : ℝ => Real.cos (c*s))
      (-c*Real.sin (c*t)) t := by
    intro t
    have hc := (hasDerivAt_id t).const_mul c
    convert (Real.hasDerivAt_cos (c*t)).comp t hc using 1; ring
  have hA : ∀ t, HasDerivAt A 0 t := by
    intro t
    convert ((hx t).mul (hcos t)).sub ((hp t).mul (hsin t)) using 1; ring
  have hB : ∀ t, HasDerivAt B 0 t := by
    intro t
    convert ((hx t).mul (hsin t)).add ((hp t).mul (hcos t)) using 1; ring
  intro t
  have h1 := zeroDerivativeGlobal A hA t 0
  have h2 := zeroDerivativeGlobal B hB t 0
  simp [A] at h1
  simp [B] at h2
  calc
    x t=(x t*Real.cos (c*t)-p t*Real.sin (c*t))*Real.cos (c*t)+
        (x t*Real.sin (c*t)+p t*Real.cos (c*t))*Real.sin (c*t) := by
      have hh := Real.sin_sq_add_cos_sq (c*t)
      nlinarith [congrArg (fun p => x t*p) hh]
    _=_ := by rw [h1,h2]

theorem quaternionRotationSolution (x p : ℝ → Q4) (c : ℝ)
    (hx : ∀ t, HasQDerivAt x (Q4.scale c (p t)) t)
    (hp : ∀ t, HasQDerivAt p (Q4.scale (-c) (x t)) t) :
    ∀ t, x t=Q4.add (Q4.scale (Real.cos (c*t)) (x 0))
      (Q4.scale (Real.sin (c*t)) (p 0)) := by
  intro t
  apply Q4.extCoordinates
  · have he := scalarRotationSolution (fun s => (x s).r) (fun s => (p s).r) c
      (fun s => (hx s).1) (fun s => (hp s).1) t
    simpa [Q4.add,Q4.scale,mul_comm] using he
  · have he := scalarRotationSolution (fun s => (x s).i) (fun s => (p s).i) c
      (fun s => (hx s).2.1) (fun s => (hp s).2.1) t
    simpa [Q4.add,Q4.scale,mul_comm] using he
  · have he := scalarRotationSolution (fun s => (x s).j) (fun s => (p s).j) c
      (fun s => (hx s).2.2.1) (fun s => (hp s).2.2.1) t
    simpa [Q4.add,Q4.scale,mul_comm] using he
  · have he := scalarRotationSolution (fun s => (x s).k) (fun s => (p s).k) c
      (fun s => (hx s).2.2.2) (fun s => (hp s).2.2.2) t
    simpa [Q4.add,Q4.scale,mul_comm] using he

theorem qUnitPhaseFirstZero (q : ℝ → Q4) (a c : ℝ)
    (ha : 0<a) (hc : 0<c) (hq : ∀ t, Q4.sqNorm (q t)=1) :
    0<Real.pi/c ∧ Q4.scale (a*Real.sin (c*(Real.pi/c))) (q (Real.pi/c))=Q4.zero ∧
      ∀ t, 0<t → t<Real.pi/c →
        Q4.scale (a*Real.sin (c*t)) (q t)≠Q4.zero := by
  refine ⟨div_pos Real.pi_pos hc,?_,?_⟩
  · have he : c*(Real.pi/c)=Real.pi := by field_simp [ne_of_gt hc]
    rw [he,Real.sin_pi,mul_zero]
    apply Q4.extCoordinates <;> simp [Q4.scale,Q4.zero]
  · intro t ht htπ hz
    have hct : 0<c*t := mul_pos hc ht
    have hctπ : c*t<Real.pi := by
      have h := (lt_div_iff₀ hc).mp htπ
      linarith
    have hsin := Real.sin_pos_of_pos_of_lt_pi hct hctπ
    have haS := mul_pos ha hsin
    have he := congrArg Q4.sqNorm hz
    have hnorm : Q4.sqNorm (Q4.scale (a*Real.sin (c*t)) (q t))=
        (a*Real.sin (c*t))^2*Q4.sqNorm (q t) := by
      simp [Q4.sqNorm,Q4.ip,Q4.scale]
      ring
    rw [hnorm,hq t,mul_one] at he
    have hp : 0<(a*Real.sin (c*t))^2 := sq_pos_of_pos haS
    rw [show Q4.sqNorm Q4.zero = 0 by simp [Q4.sqNorm,Q4.ip,Q4.zero]] at he
    linarith

theorem unitCurvaturePhaseSpeed (c : ℝ) (hc : 0<c)
    (h : Real.pi/c=Real.pi) : c=1 := by
  have hpi := Real.pi_pos
  have hmul := (div_eq_iff (ne_of_gt hc)).mp h
  nlinarith

end
end HomogeneousRanders
