import HomogeneousRanders.ActualContactSymplecticDensity

/-! Exterior differentiation of the actual one-form pullback,
derived from the product rule and symmetry of the true Hessian.
This is the local analytic naturality lemma for both coordinate
and phase-flow changes; it is not a hypothesis about dα. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ContDiff

def actualOneFormExterior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : E→E→L[ℝ]ℝ) (x u v : E) : ℝ :=
  (fderiv ℝ α x u) v-(fderiv ℝ α x v) u

theorem actualOneFormPullbackDirectional
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (α : E→E→L[ℝ]ℝ) (β : H→H→L[ℝ]ℝ) (f : E→H)
    (x u v : E)
    (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β (f x))
    (hf : ContDiffAt ℝ ∞ f x)
    (he : (fun y=>α y v)=ᶠ[nhds x](fun y=>β (f y) (fderiv ℝ f y v))) :
    (fderiv ℝ α x u) v=
      (fderiv ℝ β (f x) (fderiv ℝ f x u)) (fderiv ℝ f x v)+
      β (f x) ((fderiv ℝ (fderiv ℝ f) x u) v) := by
  let c := fun t : ℝ=>x+t • u
  have hc : HasDerivAt c u 0 := by
    simpa [c] using ((hasDerivAt_id (0:ℝ)).smul_const u).const_add x
  have hc0 : c 0=x := by simp [c]
  have hαD := hα.hasFDerivAt
  rw [←hc0] at hαD
  have hleft := (hαD.comp_hasDerivAt 0 hc).clm_apply (hasDerivAt_const (0:ℝ) v)
  have hfd := (hf.differentiableAt (by simp)).hasFDerivAt
  rw [←hc0] at hfd
  have hfc := hfd.comp_hasDerivAt 0 hc
  have hβD := hβ.hasFDerivAt
  rw [←hc0] at hβD
  have hβc := hβD.comp_hasDerivAt 0 hfc
  have hffd := ((hf.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  rw [←hc0] at hffd
  have hfcv := (hffd.comp_hasDerivAt 0 hc).clm_apply (hasDerivAt_const (0:ℝ) v)
  have hright := hβc.clm_apply hfcv
  have hT : Tendsto c (nhds 0) (nhds x) := by
    rw [←hc0]
    exact hc.continuousAt
  have hec := hT.eventually he
  have hD := hleft.unique (hright.congr_of_eventuallyEq hec)
  simpa only [Function.comp_apply,hc0,map_zero,add_zero] using hD

theorem actualOneFormExteriorPullback
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (α : E→E→L[ℝ]ℝ) (β : H→H→L[ℝ]ℝ) (f : E→H)
    (x u v : E)
    (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β (f x))
    (hf : ContDiffAt ℝ ∞ f x)
    (he : ∀ v,(fun y=>α y v)=ᶠ[nhds x](fun y=>β (f y) (fderiv ℝ f y v))) :
    actualOneFormExterior α x u v=
      actualOneFormExterior β (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) := by
  have h1 := actualOneFormPullbackDirectional α β f x u v hα hβ hf (he v)
  have h2 := actualOneFormPullbackDirectional α β f x v u hα hβ hf (he u)
  have hsym := (hf.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))).isSymmSndFDerivAt (by simp) u v
  unfold actualOneFormExterior
  rw [h1,h2,hsym]
  ring

end
end HomogeneousRanders
