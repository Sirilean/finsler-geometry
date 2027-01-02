import HomogeneousRanders.CanonicalRadialCurvature

/-!
# Euler--Lagrange under a genuine local tangent lift

Differentiate the actual tangent-lift invariance in the base and
velocity directions. In the derivative of pulled-back momentum,
the second derivative of the coordinate map is symmetric, so the
two extra terms cancel. This yields the transformed EL equation.
The subsequent source must supply the actual locally invertible
Sp chart action and differentiate the transformed spray equation.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology
open scoped BigOperators

def localMomentum {n : ℕ} (L : LocalL n) (q v : Vec (Fin n)) :
    Vec (Fin n) →L[ℝ] ℝ := fderiv ℝ (L q) v

def localBaseDerivative {n : ℕ} (L : LocalL n) (q v : Vec (Fin n)) :
    Vec (Fin n) →L[ℝ] ℝ := fderiv ℝ (fun a => L a v) q

theorem localLagrangeProductDerivative {n : ℕ} (L : LocalL n)
    (a b : ℝ → Vec (Fin n)) (t : ℝ) (u w : Vec (Fin n))
    (ha : HasDerivAt a u t) (hb : HasDerivAt b w t)
    (hL : DifferentiableAt ℝ (Function.uncurry L) (a t,b t)) :
    HasDerivAt (fun r => L (a r) (b r))
      (localBaseDerivative L (a t) (b t) u+localMomentum L (a t) (b t) w) t := by
  have h := hL.hasFDerivAt.comp_hasDerivAt t (ha.prodMk hb)
  rw [splitProductDerivative (Function.uncurry L) (a t) (b t) u w hL] at h
  exact h

/-- Velocity derivative of the true local energy equality, pulled
back by the actual coordinate derivative of a. -/
theorem localTangentLiftMomentum {n : ℕ} (L : LocalL n) (a : Vec (Fin n) → Vec (Fin n))
    (q v w : Vec (Fin n))
    (hs : DifferentiableAt ℝ (L q) v)
    (ht : DifferentiableAt ℝ (L (a q)) (fderiv ℝ a q v))
    (hinv : (fun z => L (a q) (fderiv ℝ a q z)) =ᶠ[nhds v] (L q)) :
    localMomentum L q v w=
      localMomentum L (a q) (fderiv ℝ a q v) (fderiv ℝ a q w) := by
  have h := ht.hasFDerivAt.comp v (fderiv ℝ a q).hasFDerivAt
  have he := hs.hasFDerivAt.unique (h.congr_of_eventuallyEq hinv.symm)
  exact congrArg (fun B : Vec (Fin n) →L[ℝ] ℝ => B w) he

/-- Base derivative of the same actual local tangent-lift equality.
The extra derivative of the tangent lift is retained. -/
theorem localTangentLiftBase {n : ℕ} (L : LocalL n) (a : Vec (Fin n) → Vec (Fin n))
    (q v w : Vec (Fin n))
    (hA : ContDiffAt ℝ ∞ a q)
    (hs : DifferentiableAt ℝ (fun z => L z v) q)
    (ht : DifferentiableAt ℝ (Function.uncurry L) (a q,fderiv ℝ a q v))
    (hinv : (fun z => L (a z) (fderiv ℝ a z v)) =ᶠ[nhds q] (fun z => L z v)) :
    localBaseDerivative L q v w =
      localBaseDerivative L (a q) (fderiv ℝ a q v) (fderiv ℝ a q w)+
      localMomentum L (a q) (fderiv ℝ a q v)
        (((fderiv ℝ (fderiv ℝ a) q) w) v) := by
  have hline : HasDerivAt (fun t : ℝ => q+t • w) w 0 := affineHasDerivAt q w 0
  have ha : HasDerivAt (fun t : ℝ => a (q+t • w)) (fderiv ℝ a q w) 0 := by
    exact (show HasFDerivAt a (fderiv ℝ a q) (q+(0:ℝ) • w) by rw [zero_smul,add_zero];exact (hA.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt (0:ℝ) hline
  have hd := (show HasFDerivAt (fderiv ℝ a) (fderiv ℝ (fderiv ℝ a) q) (q+(0:ℝ) • w) by rw [zero_smul,add_zero];exact ((hA.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt (0:ℝ) hline
  have hb : HasDerivAt (fun t : ℝ => fderiv ℝ a (q+t • w) v)
      (((fderiv ℝ (fderiv ℝ a) q) w) v) 0 := by
    simpa using hd.clm_apply (hasDerivAt_const (0:ℝ) v)
  have h0 : DifferentiableAt ℝ (Function.uncurry L)
      (a (q+(0:ℝ) • w),fderiv ℝ a (q+(0:ℝ) • w) v) := by simpa using ht
  have h := localLagrangeProductDerivative L _ _ 0 _ _ ha hb h0
  have hc : ContinuousAt (fun t : ℝ => q+t • w) 0 := hline.continuousAt
  have he : (fun t : ℝ => L (a (q+t • w)) (fderiv ℝ a (q+t • w) v)) =ᶠ[nhds 0]
      (fun t => L (q+t • w) v) := by
    have hT : Tendsto (fun t : ℝ => q+t • w) (nhds 0) (nhds q) := by simpa using hc.tendsto
    exact hT.eventually hinv
  have hsrc : HasDerivAt (fun t : ℝ => L (q+t • w) v)
      (localBaseDerivative L q v w) 0 := by
    exact (show HasFDerivAt (fun z => L z v) (fderiv ℝ (fun z => L z v) q) (q+(0:ℝ) • w) by rw [zero_smul,add_zero];exact hs.hasFDerivAt).comp_hasDerivAt (0:ℝ) hline
  simpa using hsrc.unique (h.congr_of_eventuallyEq he.symm)

/-- Cancellation of the actual transformed momentum derivative.
Here P is the momentum along the transformed curve, and its
derivative Dp is genuine. The original EL equation appears only
as its ordinary scalar pairing with each tangent direction. -/
theorem localELTransformCancellation {n : ℕ} (L : LocalL n)
    (a : Vec (Fin n) → Vec (Fin n))
    (q v : ℝ → Vec (Fin n)) (t : ℝ)
    (hA : ContDiffAt ℝ ∞ a (q t))
    (hq : HasDerivAt q (v t) t)
    (P : ℝ → Vec (Fin n) →L[ℝ] ℝ) (Dp : Vec (Fin n) →L[ℝ] ℝ)
    (hP : HasDerivAt P Dp t)
    (hPt : P t=localMomentum L (a (q t)) (fderiv ℝ a (q t) (v t)))
    (hEL : ∀ w, HasDerivAt (fun r => localMomentum L (q r) (v r) w)
      (localBaseDerivative L (q t) (v t) w) t)
    (hPull : ∀ w, (fun r => P r (fderiv ℝ a (q r) w)) =ᶠ[nhds t]
      (fun r => localMomentum L (q r) (v r) w))
    (hBase : ∀ w, localBaseDerivative L (q t) (v t) w=
      localBaseDerivative L (a (q t)) (fderiv ℝ a (q t) (v t)) (fderiv ℝ a (q t) w)+
      P t (((fderiv ℝ (fderiv ℝ a) (q t)) w) (v t)))
    (hsurj : Function.Surjective (fderiv ℝ a (q t))) :
    Dp=localBaseDerivative L (a (q t)) (fderiv ℝ a (q t) (v t)) := by
  ext w
  obtain ⟨u,hu⟩ := hsurj w
  have hd := (hA.fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hq
  have hdu := hd.clm_apply (hasDerivAt_const t u)
  have hprod := hP.clm_apply hdu
  have he := (hEL u).unique (hprod.congr_of_eventuallyEq (hPull u).symm)
  have h2 : ContDiffAt ℝ 2 a (q t) := hA.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))
  have hsym := h2.isSymmSndFDerivAt (by simp)
  have hb := hBase u
  rw [hsym u (v t),hu] at hb
  simp only [Function.comp_apply,map_zero,add_zero] at he
  rw [hu] at he
  rw [hPt] at he hb
  linarith

end
end HomogeneousRanders
