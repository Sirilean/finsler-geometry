import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import HomogeneousRanders.IntrinsicGradientDerivative

/-!
# Smooth local inverse of the actual Legendre gradient

The inverse function theorem is applied directly to the intrinsic
tangent gradient and actual positive Hessian equivalence, not to the
arbitrary ambient extension. The public Mathlib theorem used is
ContDiffAt.to_localInverse in
Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff

theorem actualIntrinsicGradientSmooth {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x : Vec ι) (hx : OnSphere x)
    (y : tangentSubmodule x) (hyn : y.val≠0) :
    ContDiffAt ℝ ∞ (intrinsicGradient F x hx) y := by
  let I := tangentInclusionCLM x
  let G := (roundGradientLinear (ι:=ι)).toContinuousLinearMap
  let P := (tangentProjectionLinear x hx).toContinuousLinearMap
  let E := energy F.F x
  have hE : ContDiffAt ℝ ∞ (fderiv ℝ E) y.val :=
    (fibreEnergyContDiffAt F x y.val hx y.property hyn).fderiv_right (by simp)
  have h1 := hE.comp y I.contDiff.contDiffAt
  have h2 := G.contDiff.contDiffAt.comp y h1
  have h3 := P.contDiff.contDiffAt.comp y h2
  exact h3

/-- The actual local smooth inverse at every nonzero tangent velocity,
with its center value and the inverse-gradient neighborhood property.
This does not require invertibility at the zero section. -/
theorem actualIntrinsicLocalInverse {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x : Vec ι) (hx : OnSphere x)
    (y : tangentSubmodule x) (hyn : y.val≠0) :
    ∃ g : tangentSubmodule x → tangentSubmodule x,
      ContDiffAt ℝ ∞ g (intrinsicGradient F x hx y) ∧
      g (intrinsicGradient F x hx y)=y ∧
      (∀ᶠ p in nhds (intrinsicGradient F x hx y), intrinsicGradient F x hx (g p)=p) := by
  let f := intrinsicGradient F x hx
  let E := (intrinsicHessianEquiv F x hx y hyn).toContinuousLinearEquiv
  have hs : ContDiffAt ℝ ∞ f y := actualIntrinsicGradientSmooth F x hx y hyn
  have hd : HasFDerivAt f E.toContinuousLinearMap y :=
    actualIntrinsicGradientDerivativeEquiv F x hx y hyn
  let H := hs.toOpenPartialHomeomorph f hd (by simp)
  let g := hs.localInverse hd (by simp)
  have hg : ContDiffAt ℝ ∞ g (f y) := hs.to_localInverse hd (by simp)
  have h0 : g (f y)=y := hs.localInverse_apply_image hd (by simp)
  have ht : f y∈H.target := hs.image_mem_toOpenPartialHomeomorph_target hd (by simp)
  have hf : (H : tangentSubmodule x → tangentSubmodule x)=f :=
    hs.toOpenPartialHomeomorph_coe hd (by simp)
  have hge : g=H.symm := rfl
  refine ⟨g,hg,h0,?_⟩
  filter_upwards [H.open_target.mem_nhds ht] with p hp
  change f (g p)=p
  rw [hge,←hf]
  exact H.right_inv hp

end
end HomogeneousRanders
