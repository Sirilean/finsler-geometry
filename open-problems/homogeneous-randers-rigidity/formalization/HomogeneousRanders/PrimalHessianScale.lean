import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import HomogeneousRanders.DualEnergyHessian
open scoped ContDiff

/-!
# Degree-zero Hessian and symmetry of the actual primal energy

Differentiate the exact degree-one first derivative along a tangent
line near a nonzero velocity. The Hessian therefore has degree
zero for positive scaling, without reversibility or assumptions
about the ambient extension in the normal direction.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology

theorem actualPrimalHessianScale {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x y u w : Vec ι) (a : ℝ)
    (hx : OnSphere x) (hy : Tangent x y) (hu : Tangent x u)
    (hw : Tangent x w) (hyn : y≠0) (ha : 0<a) :
    fibreHessian F.F x (a • y) u w=fibreHessian F.F x y u w := by
  let E := energy F.F x
  have hay := tangentScaled x y a hy
  have hu' := tangentScaled x u a hu
  have hane := smul_ne_zero (ne_of_gt ha) hyn
  have hs1 := (fibreEnergyContDiffAt F x (a • y) hx hay hane).fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)
  have h1clm := (show HasFDerivAt (fderiv ℝ E) (fderiv ℝ (fderiv ℝ E) (a • y)) (a • y+(0:ℝ) • (a • u)) by simpa [E] using hs1.hasFDerivAt).comp_hasDerivAt (0:ℝ) (affineHasDerivAt (a • y) (a • u) 0)
  have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ E (a • y+t • (a • u)) w)
      (a*fibreHessian F.F x (a • y) u w) 0 := by
    simpa [E,fibreHessian,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
      using h1clm.clm_apply (hasDerivAt_const (0:ℝ) w)
  have hs2 := (fibreEnergyContDiffAt F x y hx hy hyn).fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)
  have h2clm := (show HasFDerivAt (fderiv ℝ E) (fderiv ℝ (fderiv ℝ E) y) (y+(0:ℝ) • u) by simpa [E] using hs2.hasFDerivAt).comp_hasDerivAt (0:ℝ) (affineHasDerivAt y u 0)
  have h2' : HasDerivAt (fun t : ℝ => fderiv ℝ E (y+t • u) w)
      (fibreHessian F.F x y u w) 0 := by
    simpa [E,fibreHessian] using h2clm.clm_apply (hasDerivAt_const (0:ℝ) w)
  have h2 := h2'.const_mul a
  have hnear : ∀ᶠ t : ℝ in nhds 0, y+t • u≠0 := by
    have hc : Continuous (fun t : ℝ => y+t • u) := by fun_prop
    exact hc.continuousAt.eventually
      (isOpen_compl_singleton.mem_nhds (by simpa using hyn))
  have he : (fun t : ℝ => a*fderiv ℝ E (y+t • u) w) =ᶠ[nhds 0]
      (fun t => fderiv ℝ E (a • y+t • (a • u)) w) := by
    filter_upwards [hnear] with t ht
    have hform : a • y+t • (a • u)=a • (y+t • u) := by
      rw [smul_add,smul_smul,smul_smul,mul_comm t a]
    rw [hform]
    exact (energyDerivativePositiveScale F x (y+t • u) w a hx
      (tangentAffine x y u hy hu t) hw ht ha).symm
  exact mul_left_cancel₀ (ne_of_gt ha) (h1.unique (h2.congr_of_eventuallyEq he.symm))

/-- Symmetry is the actual second Frechet derivative symmetry of
a smooth energy, not a postulated Finsler curvature identity. -/
theorem actualPrimalHessianSymm {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x y u w : Vec ι)
    (hx : OnSphere x) (hy : Tangent x y) (hyn : y≠0) :
    fibreHessian F.F x y u w=fibreHessian F.F x y w u := by
  exact (fibreEnergyContDiffAt F x y hx hy hyn).isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤)) u w

end
end HomogeneousRanders
