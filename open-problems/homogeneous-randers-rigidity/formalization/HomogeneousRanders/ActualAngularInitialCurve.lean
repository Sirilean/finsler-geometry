import HomogeneousRanders.ActualVariationChartTransfer
import HomogeneousRanders.LegendreHessianEuler

/-! Every actual angular tangent direction is realized by a
smooth curve in the original F-unit indicatrix. No choice of
independent Jacobi initial data is inserted into the flow. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set

theorem actualNormFibreSmooth {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x y : Vec ι) (hx : OnSphere x) (hy : Tangent x y) (hyn : y≠0) :
    ContDiffAt ℝ ∞ (F.F x) y :=
  (F.smoothSlit.contDiffAt (slitAmbientOpen.mem_nhds (tangentSlitMember x y hx hy hyn))).comp y
    (by fun_prop : ContDiffAt ℝ ∞ (fun z : Vec ι => (x,z)) y)

theorem actualNormDerivativeAtUnit {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x y u : Vec ι) (hx : OnSphere x) (hy : Tangent x y)
    (hunit : F.F x y=1) (hu : Tangent x u) :
    fderiv ℝ (F.F x) y u=fibreHessian F.F x y y u := by
  have hyn : y≠0 := by intro h;rw [h,F.zero x hx] at hunit;norm_num at hunit
  have hd := (actualNormFibreSmooth F x y hx hy hyn).differentiableAt (by simp)
  have hD := (hd.hasFDerivAt.pow 2).mul_const (2:ℝ)⁻¹
  have he : fderiv ℝ (energy F.F x) y u=fderiv ℝ (F.F x) y u := by
    have h := congrArg (fun A : Vec ι→L[ℝ]ℝ=>A u) hD.fderiv
    simpa [energy,hunit,div_eq_mul_inv] using h
  rw [energyHessianEulerActual F x y u hx hy hu hyn]
  exact he.symm

def actualAngularCurve {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x y u : Vec ι) (s : ℝ) : Vec ι :=
  (F.F x (y+s • u))⁻¹ • (y+s • u)

theorem actualAngularCurveSpec {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x y u : Vec ι)
    (hx : OnSphere x) (hy : Tangent x y) (hu : Tangent x u)
    (hunit : F.F x y=1) (horth : fibreHessian F.F x y y u=0) :
    actualAngularCurve F x y u 0=y ∧
    HasDerivAt (actualAngularCurve F x y u) u 0 ∧
    (∀ᶠ s in nhds (0:ℝ), (x,actualAngularCurve F x y u s)∈finslerUnitTangentLocus F) := by
  have hyn : y≠0 := by intro h;rw [h,F.zero x hx] at hunit;norm_num at hunit
  have hlin := affineHasDerivAt y u 0
  have hlin0 : y+(0:ℝ) • u=y := by simp
  have hs := (actualNormFibreSmooth F x y hx hy hyn).differentiableAt (by simp)
  have hd : HasDerivAt (fun s : ℝ => F.F x (y+s • u)) 0 0 := by
    rw [←hlin0] at hs
    have h := hs.hasFDerivAt.comp_hasDerivAt 0 hlin
    simpa [actualNormDerivativeAtUnit F x y u hx hy hunit hu,horth] using h
  have hpos : ∀ᶠ s in nhds (0:ℝ), 0<F.F x (y+s • u) := by
    exact hd.continuousAt.eventually (lt_mem_nhds (by simp [hunit] : 0 < F.F x (y+(0:ℝ) • u)))
  have h0 : actualAngularCurve F x y u 0=y := by simp [actualAngularCurve,hunit]
  have hd' := (hd.inv (by simp [hunit])).smul hlin
  refine ⟨h0,by simpa [actualAngularCurve,hunit] using hd',?_⟩
  filter_upwards [hpos] with s hs'
  have htan : Tangent x (y+s • u) := by
    unfold Tangent at *
    simp [dotAddRight,dotSmulRight,hy,hu]
  refine ⟨hx,?_,?_⟩
  · unfold actualAngularCurve Tangent
    rw [dotSmulRight,show dot x (y+s • u)=0 from htan,mul_zero]
  · unfold actualAngularCurve
    rw [F.posHomogeneous _ _ _ hx htan (inv_pos.mpr hs'),inv_mul_cancel₀ (ne_of_gt hs')]

end
end HomogeneousRanders
