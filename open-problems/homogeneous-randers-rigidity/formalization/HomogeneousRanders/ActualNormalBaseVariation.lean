import HomogeneousRanders.ActualAngularJacobiNormalField
import HomogeneousRanders.LocalScalarCurvatureFunction

/-! A genuine nonzero normal field at any prescribed time can
be obtained by varying the original base point with a normal
initial displacement, projecting the initial velocity onto
the moving tangent space and normalizing by the actual F.
The resulting first variation is globally normal by the
previous exact momentum conservation argument. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set

theorem actualNormalDirectionExists {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n) (hn : 2≤n)
    (x y : Vec ι) (hx : OnSphere x) (hy : Tangent x y) (hunit : F.F x y=1) :
    ∃ w : Vec ι, w≠0 ∧ Tangent x w ∧ fibreHessian F.F x y y w=0 := by
  obtain ⟨C,q,hq,hbase⟩ := hAtlas x hx
  have hyt : Tangent (C.X q) y := by rwa [hbase]
  obtain ⟨v,hv,huniq⟩ := C.tangentBijective q hq y hyt
  have hyn : y≠0 := by intro h;rw [h,F.zero x hx] at hunit;norm_num at hunit
  have hvn : v≠0 := by intro h;rw [h,map_zero] at hv;exact hyn hv.symm
  obtain ⟨a,ha,han⟩ := positiveNormalExists hn (gMatrix (chartEnergy F C) q v) v hvn
    (fun u hu=>actualChartMatrixPositive F C q v u hq hvn hu)
  refine ⟨fderiv ℝ C.X q a,chartTangentNonzero C q a hq ha,?_,?_⟩
  · rw [←hbase]
    exact C.tangentImage q hq a
  · have h := actualChartBilinearHessian F C q v a v hq hvn
    rw [hbase,hv] at h
    rw [actualPrimalHessianSymm F x y (fderiv ℝ C.X q a) y hx hy hyn] at h
    exact h.symm.trans han

def actualBaseUnitCurve {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x y w : Vec ι) (s : ℝ) : Vec ι×Vec ι :=
  let X := (roundLength (x+s • w))⁻¹ • (x+s • w)
  let Y := tangentProjection X y
  (X,(F.F X Y)⁻¹ • Y)

theorem actualBaseUnitCurveSpec {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x y w : Vec ι) (hx : OnSphere x)
    (hy : Tangent x y) (hw : Tangent x w) (hunit : F.F x y=1) :
    actualBaseUnitCurve F x y w 0=(x,y) ∧
    ∃ u : Vec ι×Vec ι, u.1=w ∧ HasDerivAt (actualBaseUnitCurve F x y w) u 0 ∧
      (∀ᶠ s in nhds (0:ℝ),actualBaseUnitCurve F x y w s∈finslerUnitTangentLocus F) := by
  let X := fun s : ℝ=>(roundLength (x+s • w))⁻¹ • (x+s • w)
  let Y := fun s=>tangentProjection (X s) y
  let Z := fun s=>(X s,(F.F (X s) (Y s))⁻¹ • Y s)
  have hx1 : dot x x=1 := hx
  have hxy : dot x y=0 := hy
  have hxw : dot x w=0 := hw
  have hX0 : X 0=x := by simp [X,roundLength,hx1]
  have hY0 : Y 0=y := by funext i;simp [Y,hX0,tangentProjection,hx1,hxy]
  have hZ0 : Z 0=(x,y) := by simp [Z,hX0,hY0,hunit]
  have hlin := affineHasDerivAt x w 0
  have hdot := dotCurveDerivativeActual (fun s=>x+s • w) (fun s=>x+s • w) 0 w w hlin hlin
  have hdot' : HasDerivAt (fun s : ℝ=>dot (x+s • w) (x+s • w)) 0 0 := by
    simpa [hxw,dotComm w x] using hdot
  have hr : HasDerivAt (fun s : ℝ=>roundLength (x+s • w)) 0 0 := by
    unfold roundLength
    simpa [hx1] using hdot'.sqrt (by simp [hx1])
  have hX : HasDerivAt X w 0 := by
    have h := (hr.inv (by simp [roundLength,hx1])).smul hlin
    simpa [roundLength,hx1] using h
  have hXnear : ∀ᶠ s in nhds (0:ℝ), x+s • w≠0 := by
    have hne : x≠0 := by intro h;rw [h] at hx1;simp [dot] at hx1
    exact hlin.continuousAt.eventually_ne (by simpa using hne)
  have hXS : ∀ᶠ s in nhds (0:ℝ), OnSphere (X s) := by
    filter_upwards [hXnear] with s hs
    exact normalizedRoundDirection _ hs
  have hYd : DifferentiableAt ℝ Y 0 := by
    unfold Y tangentProjection
    have hX' := hX.differentiableAt
    have hnum : DifferentiableAt ℝ (fun s=>dot (X s) y) 0 := by
      unfold dot;fun_prop
    have hden : DifferentiableAt ℝ (fun s=>dot (X s) (X s)) 0 := by
      unfold dot;fun_prop
    have hfrac := hnum.div hden (by rw [hX0,hx1];norm_num)
    apply differentiableAt_pi.2
    intro i
    exact (differentiableAt_const (y i)).sub (hfrac.mul ((ContinuousLinearMap.proj i : Vec ι →L[ℝ] ℝ).differentiableAt.comp 0 hX'))
  have hyn : y≠0 := by intro h;rw [h,F.zero _ hx] at hunit;norm_num at hunit
  have hF := (F.smoothSlit.contDiffAt
    (slitAmbientOpen.mem_nhds (tangentSlitMember x y hx hy hyn))).differentiableAt (by simp)
  have hXY0 : (X 0,Y 0)=(x,y) := by rw [hX0,hY0]
  rw [←hXY0] at hF
  have hFY := hF.comp 0 (hX.differentiableAt.prodMk hYd)
  change DifferentiableAt ℝ (fun s => F.F (X s) (Y s)) 0 at hFY
  have hFY0 : F.F (X 0) (Y 0)=1 := by rw [hX0,hY0,hunit]
  have hnorm : DifferentiableAt ℝ (fun s=>(F.F (X s) (Y s))⁻¹ • Y s) 0 :=
    (hFY.inv (by change F.F (X 0) (Y 0) ≠ 0;rw [hFY0];norm_num)).smul hYd
  have hZd := hX.prodMk hnorm.hasDerivAt
  have hFpos : ∀ᶠ s in nhds (0:ℝ), 0<F.F (X s) (Y s) :=
    hFY.continuousAt.eventually (lt_mem_nhds (by rw [hFY0];norm_num : 0 < F.F (X 0) (Y 0)))
  refine ⟨hZ0,⟨(w,deriv (fun s=>(F.F (X s) (Y s))⁻¹ • Y s) 0),rfl,hZd,?_⟩⟩
  filter_upwards [hXS,hFpos] with s hs hp
  have hYt : Tangent (X s) (Y s) := normalProjectionNormal _ _ hs
  change (X s,(F.F (X s) (Y s))⁻¹ • Y s)∈finslerUnitTangentLocus F
  refine ⟨hs,?_,?_⟩
  · unfold Tangent at hYt ⊢;rw [dotSmulRight,hYt,mul_zero]
  · rw [F.posHomogeneous _ _ _ hs hYt (inv_pos.mpr hp),inv_mul_cancel₀ (ne_of_gt hp)]

end
end HomogeneousRanders
