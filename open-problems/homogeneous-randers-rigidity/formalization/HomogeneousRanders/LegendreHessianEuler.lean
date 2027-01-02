import HomogeneousRanders.LegendreConjugacy

/-!
# The intrinsic Hessian Euler identity

Only tangent evaluation directions are differentiated. This matters
because the ambient extension of F is not prescribed in the normal
direction to the base sphere.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter
open scoped ContDiff

theorem tangentAffine {ι : Type*} [Fintype ι]
    (x y u : Vec ι) (hy : Tangent x y) (hu : Tangent x u) (t : ℝ) :
    Tangent x (y+t • u) := by
  change dot x (y+t • u)=0
  rw [dotAddRight,dotSmulRight,show dot x y=0 from hy,show dot x u=0 from hu]
  ring

/-- Positive homogeneity of the first derivative of the actual energy,
on the tangent directions where the primal norm is defined. -/
theorem energyDerivativePositiveScale {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x y u : Vec ι) (a : ℝ)
    (hx : OnSphere x) (hy : Tangent x y) (hu : Tangent x u)
    (hyn : y≠0) (ha : 0<a) :
    fderiv ℝ (energy F.F x) (a • y) u=a*fderiv ℝ (energy F.F x) y u := by
  have hya := tangentScaled x y a hy
  have hyan := smul_ne_zero (ne_of_gt ha) hyn
  have haE := (fibreEnergyContDiffAt F x (a • y) hx hya hyan).differentiableAt (by simp)
  have hE := (fibreEnergyContDiffAt F x y hx hy hyn).differentiableAt (by simp)
  let E := energy F.F x
  have h1 : HasDerivAt (fun t : ℝ => E (a • y+t • (a • u)))
      (a*fderiv ℝ E (a • y) u) 0 := by
    have hb : HasFDerivAt E (fderiv ℝ E (a • y)) (a • y+(0:ℝ) • (a • u)) := by simpa [E] using haE.hasFDerivAt
    simpa only [map_smul,smul_eq_mul,Function.comp_def] using hb.comp_hasDerivAt 0
      (affineHasDerivAt (a • y) (a • u) 0)
  have h2 : HasDerivAt (fun t : ℝ => a^2*E (y+t • u))
      (a^2*fderiv ℝ E y u) 0 := by
    have h : HasDerivAt (fun t : ℝ => E (y+t • u)) (fderiv ℝ E y u) 0 := by
      have hb : HasFDerivAt E (fderiv ℝ E y) (y+(0:ℝ) • u) := by simpa [E] using hE.hasFDerivAt
      exact hb.comp_hasDerivAt 0 (affineHasDerivAt y u 0)
    exact h.const_mul (a^2)
  have he : (fun t : ℝ => E (a • y+t • (a • u))) =
      (fun t : ℝ => a^2*E (y+t • u)) := by
    funext t
    rw [show a • y+t • (a • u)=a • (y+t • u) by rw [smul_add,smul_smul,smul_smul,mul_comm t a]]
    exact energyNonnegativeScale F x (y+t • u) hx (tangentAffine x y u hy hu t) a ha.le
  rw [he] at h1
  have hc := h1.unique h2
  apply mul_left_cancel₀ (ne_of_gt ha)
  convert hc using 1; ring

/-- Equation g_y(y,u)=dE_y(u), obtained by differentiating
the preceding first-derivative homogeneity near scale one. -/
theorem energyHessianEulerActual {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x y u : Vec ι)
    (hx : OnSphere x) (hy : Tangent x y) (hu : Tangent x u) (hyn : y≠0) :
    fibreHessian F.F x y y u=fderiv ℝ (energy F.F x) y u := by
  let E := energy F.F x
  have h := (fibreEnergyContDiffAt F x y hx hy hyn).fderiv_right (m := ∞) (by simp)
  have hline : HasDerivAt (fun t : ℝ => t • y) y 1 := by
    simpa using (hasDerivAt_id (1:ℝ)).smul_const y
  have hb : HasFDerivAt (fderiv ℝ E) (fderiv ℝ (fderiv ℝ E) y) ((1:ℝ) • y) := by simpa [E] using (h.differentiableAt (by simp)).hasFDerivAt
  have hclm := hb.comp_hasDerivAt (1:ℝ) hline
  have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ E (t • y) u)
      (fibreHessian F.F x y y u) 1 := by
    simpa [E,fibreHessian,Function.comp_def] using hclm.clm_apply (hasDerivAt_const (1:ℝ) u)
  have h2 : HasDerivAt (fun t : ℝ => t*fderiv ℝ E y u)
      (fderiv ℝ E y u) 1 := by
    simpa using (hasDerivAt_id (1:ℝ)).mul_const (fderiv ℝ E y u)
  have he : (fun t : ℝ => fderiv ℝ E (t • y) u) =ᶠ[nhds 1]
      (fun t : ℝ => t*fderiv ℝ E y u) := by
    filter_upwards [lt_mem_nhds (show (0:ℝ)<1 by norm_num)] with t ht
    exact energyDerivativePositiveScale F x y u t hx hy hu hyn ht
  exact h1.unique (h2.congr_of_eventuallyEq he)

/-- A genuine primal Legendre optimum has its actual normal
Hessian-orthogonal plane equal to the kernel of the given covector. -/
theorem actualLegendreNormalPlane {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p : Vec ι)
    (hx : OnSphere x) (hp : Tangent x p) (hpn : p≠0) :
    ∃ z, Tangent x z ∧ z≠0 ∧ F.F x z=support F.F x p ∧
      ∀ u, Tangent x u → fibreHessian F.F x z z u=dot p u := by
  obtain ⟨z,hz,hzn,hF,hgrad⟩ := actualEnergyLegendre F x p hx hp hpn
  refine ⟨z,hz,hzn,hF,?_⟩
  intro u hu
  rw [energyHessianEulerActual F x z u hx hz hu hzn,hgrad u hu]

end
end HomogeneousRanders
