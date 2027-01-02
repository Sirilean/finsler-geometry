import HomogeneousRanders.LegendreHessianEuler
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Scalar Jacobi equation at unit curvature

The two rotating coefficients have derivative zero by the ordinary
product rule. This proves the exact solution and its first positive
zero without importing an assumed explicit differential-equation
solution. Actual conversion from the canonical spray is separate.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem zeroDerivativeGlobal (f : ℝ → ℝ)
    (h : ∀ t, HasDerivAt f 0 t) (a b : ℝ) : f a=f b := by
  have ord : ∀ u v, u<v → f u=f v := by
    intro u v huv
    have hc : ContinuousOn f (Set.Icc u v) := fun t _ =>
      (h t).continuousAt.continuousWithinAt
    have hd : DifferentiableOn ℝ f (Set.Ioo u v) := fun t _ =>
      (h t).differentiableAt.differentiableWithinAt
    obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope f huv hc hd
    rw [(h t).deriv] at he
    have hzero : f v-f u=0 := by
      have hden : v-u≠0 := ne_of_gt (sub_pos.mpr huv)
      exact (div_eq_zero_iff.mp he.symm).resolve_right hden
    linarith
  rcases lt_trichotomy a b with hab|hab|hab
  · exact ord a b hab
  · rw [hab]
  · exact (ord b a hab).symm

theorem scalarJacobiCosSin
    (f g : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (-f t) t) :
    ∀ t, f t=f 0*Real.cos t+g 0*Real.sin t := by
  let a := fun t => f t*Real.cos t-g t*Real.sin t
  let b := fun t => f t*Real.sin t+g t*Real.cos t
  have ha : ∀ t, HasDerivAt a 0 t := by
    intro t
    have h := ((hf t).mul (Real.hasDerivAt_cos t)).sub
      ((hg t).mul (Real.hasDerivAt_sin t))
    convert h using 1; ring
  have hb : ∀ t, HasDerivAt b 0 t := by
    intro t
    have h := ((hf t).mul (Real.hasDerivAt_sin t)).add
      ((hg t).mul (Real.hasDerivAt_cos t))
    convert h using 1; ring
  intro t
  have hA := zeroDerivativeGlobal a ha t 0
  have hB := zeroDerivativeGlobal b hb t 0
  simp [a] at hA
  simp [b] at hB
  calc
    f t = (f t*Real.cos t-g t*Real.sin t)*Real.cos t+
          (f t*Real.sin t+g t*Real.cos t)*Real.sin t := by
        have hc := Real.sin_sq_add_cos_sq t
        nlinarith [congrArg (fun x => f t*x) hc]
    _ = _ := by rw [hA,hB]

theorem scalarJacobiInitialZero
    (f g : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (-f t) t)
    (h0 : f 0=0) (h1 : g 0=1) :
    ∀ t, f t=Real.sin t := by
  intro t
  rw [scalarJacobiCosSin f g hf hg t,h0,h1,zero_mul,one_mul,zero_add]

theorem scalarJacobiFirstPositiveZero
    (f g : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (-f t) t)
    (h0 : f 0=0) (h1 : g 0=1) :
    0<Real.pi ∧ f Real.pi=0 ∧ ∀ t, 0<t → t<Real.pi → f t≠0 := by
  have he := scalarJacobiInitialZero f g hf hg h0 h1
  refine ⟨Real.pi_pos,by rw [he,Real.sin_pi],?_⟩
  intro t ht htπ
  rw [he]
  exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi ht htπ)

/-- The Wronskian of two solutions of the same scalar equation is
constant, including variable scalar curvature. -/
theorem scalarJacobiWronskian
    (k f g fp gp : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (fp t) t)
    (hg : ∀ t, HasDerivAt g (gp t) t)
    (hfp : ∀ t, HasDerivAt fp (-k t*f t) t)
    (hgp : ∀ t, HasDerivAt gp (-k t*g t) t) :
    ∀ t, fp t*g t-f t*gp t=fp 0*g 0-f 0*gp 0 := by
  let W := fun t => fp t*g t-f t*gp t
  have hd : ∀ t, HasDerivAt W 0 t := by
    intro t
    have h := ((hfp t).mul (hg t)).sub ((hf t).mul (hgp t))
    convert h using 1; ring
  intro t
  exact zeroDerivativeGlobal W hd t 0

/-- A normalized initial fundamental pair cannot vanish simultaneously:
its Wronskian is nonzero. At a zero of s its derivative is nonzero.
This gives the simple-zero test used in the common-time argument. -/
theorem normalizedJacobiZeroSimple
    (k s c sp cp : ℝ → ℝ)
    (hs : ∀ t, HasDerivAt s (sp t) t)
    (hc : ∀ t, HasDerivAt c (cp t) t)
    (hsp : ∀ t, HasDerivAt sp (-k t*s t) t)
    (hcp : ∀ t, HasDerivAt cp (-k t*c t) t)
    (hs0 : s 0=0) (hsp0 : sp 0=1) (hc0 : c 0=1)
    (t : ℝ) (ht : s t=0) : sp t≠0 := by
  have hw := scalarJacobiWronskian k s c sp cp hs hc hsp hcp t
  rw [hs0,hsp0,hc0,ht,zero_mul,sub_zero,one_mul,zero_mul,sub_zero] at hw
  intro hz
  rw [hz,zero_mul] at hw
  norm_num at hw

end
end HomogeneousRanders
