import HomogeneousRanders.ActualSU2BodyGradient
import HomogeneousRanders.SupportHessianPositive

/-! The actual normal support Hessian in left trivialization.
A linear isometric quaternionic identification transports both
derivatives and strict positivity. In particular B is not an
independently supplied matrix. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

def su2BodyHessian (F : SphereMetric (QIndex 1)) (v u w : Vec (Fin 3)) : ℝ :=
  ((fderiv ℝ (fderiv ℝ (bodySupport F)) v) u) w

theorem su2RightLinearTangent (x : Vec (QIndex 1)) (hx : OnSphere x)
    (v : Vec (Fin 3)) : Tangent x (su2BodyRightLinear x v) := by
  change dot x (rightAct x (imag3 v))=0
  rw [←qHermRealPart,qHermRightActionActual,qHermUnitFromSphere x hx,Q4.oneMul]
  rfl

theorem su2RightLinearNorm (x : Vec (QIndex 1)) (hx : OnSphere x)
    (v : Vec (Fin 3)) :
    dot (su2BodyRightLinear x v) (su2BodyRightLinear x v)=dot v v := by
  change dot (rightAct x (imag3 v)) (rightAct x (imag3 v))=dot v v
  rw [realRightActionNorm,show dot x x=1 from hx,one_mul,imag3Norm]

theorem su2RightLinearPairing (x : Vec (QIndex 1)) (hx : OnSphere x)
    (v w : Vec (Fin 3)) :
    dot (su2BodyRightLinear x v) (su2BodyRightLinear x w)=dot v w := by
  let A := su2BodyRightLinear x
  have hv := su2RightLinearNorm x hx v
  have hw := su2RightLinearNorm x hx w
  have huv := su2RightLinearNorm x hx (v+w)
  change dot (A (v+w)) (A (v+w))=dot (v+w) (v+w) at huv
  rw [map_add] at huv
  simp only [dotAddLeft,dotAddRight] at huv
  rw [dotSwapActual (A w) (A v),dotSwapActual w v] at huv
  linarith

theorem su2RightLinearNonzero (x : Vec (QIndex 1)) (hx : OnSphere x)
    (v : Vec (Fin 3)) (hv : v≠0) : su2BodyRightLinear x v≠0 := by
  intro h
  have hh := su2RightLinearNorm x hx v
  rw [h] at hh
  apply (ne_of_gt (roundDotSelfPositive v hv))
  simpa [dot] using hh.symm

theorem actualSU2BodyHessianRegistration (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (x : Vec (QIndex 1)) (hx : OnSphere x)
    (v u w : Vec (Fin 3)) (hv : v≠0) :
    su2BodyHessian F v u w =
      supportHessian F x (su2BodyRightLinear x v)
        (su2BodyRightLinear x u) (su2BodyRightLinear x w) := by
  let A := (su2BodyRightLinear x).toContinuousLinearMap
  let H := support F.F x
  have hH : ∀ z, H (A z)=bodySupport F z := fun z =>
    actualBodyRightSupportIdentity F hF x hx z
  have hD : ∀ z, z≠0 →
      fderiv ℝ (bodySupport F) z w=fderiv ℝ H (A z) (A w) := by
    intro z hz
    have hs := (actualAmbientSupportSmooth F x (A z) hx
      (su2RightLinearTangent x hx z) (su2RightLinearNonzero x hx z hz)).differentiableAt (by simp)
    have hd := hs.hasFDerivAt.comp z A.hasFDerivAt
    have he : (fun y => H (A y))=bodySupport F := funext hH
    change HasFDerivAt (fun y => H (A y)) _ z at hd
    rw [he] at hd
    have h := congrArg (fun L : Vec (Fin 3) →L[ℝ] ℝ => L w) hd.fderiv
    simpa using h
  have hs := (actualAmbientSupportSmooth F x (A v) hx
    (su2RightLinearTangent x hx v) (su2RightLinearNonzero x hx v hv)).fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)
  have hb : ContDiffAt ℝ ∞ (bodySupport F) v := by
    have h := (actualAmbientSupportSmooth F x (A v) hx
      (su2RightLinearTangent x hx v) (su2RightLinearNonzero x hx v hv)).comp v A.contDiff.contDiffAt
    exact (funext hH) ▸ h
  have hp : HasDerivAt (fun t : ℝ => A v+t • A u) (A u) 0 := affineHasDerivAt _ _ _
  have hq := hs.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hp (by simp)
  have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ H (A v+t • A u) (A w))
      (supportHessian F x (A v) (A u) (A w)) 0 := by
    simpa [supportHessian,H] using hq.clm_apply (hasDerivAt_const (0:ℝ) (A w))
  have h2' := (hb.fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ)
    (affineHasDerivAt v u 0) (by simp)
  have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ (bodySupport F) (v+t • u) w)
      (su2BodyHessian F v u w) 0 := by
    simpa [su2BodyHessian] using h2'.clm_apply (hasDerivAt_const (0:ℝ) w)
  have hc : Continuous (fun t : ℝ => v+t • u) := by fun_prop
  have hnear : ∀ᶠ t : ℝ in nhds 0, v+t • u≠0 :=
    hc.continuousAt.eventually (isOpen_compl_singleton.mem_nhds (by simpa using hv))
  have he : (fun t : ℝ => fderiv ℝ H (A v+t • A u) (A w)) =ᶠ[nhds 0]
      (fun t : ℝ => fderiv ℝ (bodySupport F) (v+t • u) w) := by
    filter_upwards [hnear] with t ht
    rw [hD _ ht,map_add,map_smul]
  exact h2.unique (h1.congr_of_eventuallyEq he.symm)

theorem actualSU2BodyHessianPositive (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (v u : Vec (Fin 3)) (hv : dot v v=1)
    (hvu : dot v u=0) (hu : u≠0) : 0<su2BodyHessian F v u u := by
  let x := baseX (by decide : 1≤1)
  have hx : OnSphere x := quaternionicBaseXUnit _
  have hvne : v≠0 := by intro he; rw [he] at hv; simp [dot] at hv
  rw [actualSU2BodyHessianRegistration F hF x hx v u u hvne]
  apply actualSupportHessianNormalPositive F x _ _
  · exact hx
  · exact su2RightLinearTangent x hx v
  · rw [su2RightLinearNorm x hx, hv]
  · exact su2RightLinearTangent x hx u
  · rw [su2RightLinearPairing x hx,hvu]
  · exact su2RightLinearNonzero x hx u hu

theorem actualSU2BodyHessianRadial (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (v u : Vec (Fin 3)) (hv : v≠0) :
    su2BodyHessian F v v u=0 := by
  let x := baseX (by decide : 1≤1)
  have hx : OnSphere x := quaternionicBaseXUnit _
  rw [actualSU2BodyHessianRegistration F hF x hx v v u hv]
  exact supportHessianRadialActual F x _ _ hx (su2RightLinearTangent x hx v)
    (su2RightLinearTangent x hx u) (su2RightLinearNonzero x hx v hv)

end
end HomogeneousRanders
