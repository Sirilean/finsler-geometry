import HomogeneousRanders.NormalInverse

/-!
# From the scalar mixed correction to radial gradient

These are the exact analytic and algebraic steps used in equation (4.5).
The source of scalarity is still the actual isotropy Jacobi-field
geometry, not a premise of a claimed finished rigidity theorem.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators

theorem scalarResidualPreservesLine {V : Type*}
    [AddCommGroup V] [Module ℝ V] (c d m : ℝ)
    (Q : V →ₗ[ℝ] V) (v : V) (hc : c≠0) (hv : v≠0)
    (he : (c*d) • v+(c⁻¹+d*m) • Q v=0) :
    ∃ a : ℝ, Q v=a • v := by
  have hden : c⁻¹+d*m≠0 := by
    intro h
    rw [h,zero_smul,add_zero] at he
    have hcd := (smul_eq_zero.mp he).resolve_right hv
    have hd := (mul_eq_zero.mp hcd).resolve_left hc
    rw [hd,zero_mul,add_zero] at h
    exact (inv_ne_zero hc) h
  refine ⟨-(c*d)/(c⁻¹+d*m),?_⟩
  have hw : (c⁻¹+d*m) • Q v=(-(c*d)) • v := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_right he
  calc
    Q v=(c⁻¹+d*m)⁻¹ • ((c⁻¹+d*m) • Q v) := by
      rw [smul_smul,inv_mul_cancel₀ hden,one_smul]
    _=_ := by rw [hw,smul_smul,div_eq_mul_inv,mul_comm]

theorem zeroDerivativeClosed01 (f : ℝ → ℝ)
    (h : ∀ t∈Set.Icc (0:ℝ) 1, HasDerivAt f 0 t) :
    f 1=f 0 := by
  have hc : ContinuousOn f (Set.Icc (0:ℝ) 1) :=
    fun t ht => (h t ht).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ f (Set.Ioo (0:ℝ) 1) :=
    fun t ht => (h t ⟨ht.1.le,ht.2.le⟩).differentiableAt.differentiableWithinAt
  obtain ⟨r,hr,he⟩ := exists_deriv_eq_slope f (by norm_num : (0:ℝ)<1) hc hd
  rw [(h r ⟨hr.1.le,hr.2.le⟩).deriv] at he
  norm_num at he
  linarith

/-- The Hessian maps the radial direction into its line; integrating
the perpendicular component of the gradient along that same ray
shows that the gradient minus its value at the center is radial.
The derivative hypothesis refers to the actual scalar coordinate
curve of the gradient, avoiding an unjustified global smoothness claim. -/
theorem gradientRadialPairing {ι : Type*} [Fintype ι]
    (g : Vec ι → Vec ι) (v w : Vec ι) (hw : dot v w=0)
    (hder : ∀ t∈Set.Icc (0:ℝ) 1, ∃ a : ℝ,
      HasDerivAt (fun s : ℝ => dot (g (s • v)) w) (a*dot v w) t) :
    dot (g v-g 0) w=0 := by
  have hz : ∀ t∈Set.Icc (0:ℝ) 1,
      HasDerivAt (fun s : ℝ => dot (g (s • v)) w) 0 t := by
    intro t ht
    obtain ⟨a,ha⟩ := hder t ht
    simpa [hw] using ha
  have he := zeroDerivativeClosed01 _ hz
  simp only [one_smul,zero_smul] at he
  rw [dotSubLeft,he,sub_self]

/-- Linear-algebra characterization of the line spanned by v;
the perpendicular test vector is constructed, not assumed to exist. -/
theorem annihilatorOfPerpIsLine {ι : Type*} [Fintype ι]
    (v z : Vec ι) (hv : v≠0)
    (h : ∀ w, dot v w=0 → dot z w=0) :
    ∃ a : ℝ, z=a • v := by
  let a := dot v z/dot v v
  let w := z-a • v
  have hvv := roundDotSelfPositive v hv
  have hw : dot v w=0 := by
    unfold w a
    rw [dotSubRight,dotSmulRight]
    field_simp [ne_of_gt hvv]
    ring
  have hz := h w hw
  have hww : dot w w=0 := by
    change dot (z-a • v) w=0
    rw [dotSubLeft,dotSmulLeft,hz,hw,mul_zero,sub_zero]
  have hw0 : w=0 := roundDotSelfZero w hww
  exact ⟨a,sub_eq_zero.mp hw0⟩

theorem gradientRadialFromLineHessian {ι : Type*} [Fintype ι]
    (g : Vec ι → Vec ι) (v : Vec ι) (hv : v≠0)
    (h : ∀ w, dot v w=0 → ∀ t∈Set.Icc (0:ℝ) 1, ∃ a : ℝ,
       HasDerivAt (fun s : ℝ => dot (g (s • v)) w) (a*dot v w) t) :
    ∃ a : ℝ, g v-g 0=a • v :=
  annihilatorOfPerpIsLine v (g v-g 0) hv
    (fun w hw => gradientRadialPairing g v w hw (h w hw))

/-- On any actual smooth constant-length curve, the radial gradient
has zero derivative after subtracting the center linear term. The
derivative zero conclusion holds pointwise and does not need a
chosen angular chart. -/
theorem radialGradientConstantAlongSphere
    {ι : Type*} [Fintype ι] (f : Vec ι → ℝ) (g : Vec ι → Vec ι)
    (γ : ℝ → Vec ι) (w : Vec ι) (_r : ℝ)
    (hγ : ∀ t∈Set.Icc (0:ℝ) 1, DifferentiableAt ℝ γ t)
    (horth : ∀ t∈Set.Icc (0:ℝ) 1, dot (γ t) (deriv γ t)=0)
    (hgrad : ∀ t∈Set.Icc (0:ℝ) 1, HasFDerivAt f (dotCLM (g (γ t))) (γ t))
    (hrad : ∀ t∈Set.Icc (0:ℝ) 1, ∃ a : ℝ, g (γ t)-w=a • γ t) :
    f (γ 1)-dot (γ 1) w=f (γ 0)-dot (γ 0) w := by
  apply zeroDerivativeClosed01 (fun t => f (γ t)-dot (γ t) w)
  intro t ht
  have hcurve := (hγ t ht).hasDerivAt
  have hf := (hgrad t ht).comp_hasDerivAt t hcurve
  have hlin := (dotCLM w).hasFDerivAt.comp_hasDerivAt t hcurve
  obtain ⟨a,ha⟩ := hrad t ht
  have hc : dotCLM (g (γ t)) (deriv γ t)-dotCLM w (deriv γ t)=0 := by
    rw [dotCLM_apply,dotCLM_apply,←dotSubRight,ha,dotSmulRight,dotSwapActual (deriv γ t) (γ t),horth t ht,mul_zero]
  have hsub := hf.sub hlin
  rw [hc] at hsub
  simpa only [Function.comp_def,Pi.sub_apply,dotCLM_apply] using hsub

end
end HomogeneousRanders
