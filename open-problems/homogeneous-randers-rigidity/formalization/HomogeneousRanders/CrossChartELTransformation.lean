import HomogeneousRanders.ActualLocalUnitGeodesic

/-! The same chain-rule cancellation for two different chart
Lagrangians representing one Finsler energy. This is needed to
glue the actual local geodesics and obtain a chart-independent spray. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology
open scoped BigOperators

theorem crossChartTangentLiftMomentum {n : ℕ} (L M : LocalL n) (a : Vec (Fin n) → Vec (Fin n))
    (q v w : Vec (Fin n))
    (hs : DifferentiableAt ℝ (L q) v)
    (ht : DifferentiableAt ℝ (M (a q)) (fderiv ℝ a q v))
    (hinv : (fun z => M (a q) (fderiv ℝ a q z)) =ᶠ[nhds v] (L q)) :
    localMomentum L q v w=
      localMomentum M (a q) (fderiv ℝ a q v) (fderiv ℝ a q w) := by
  have h := ht.hasFDerivAt.comp v (fderiv ℝ a q).hasFDerivAt
  have he := hs.hasFDerivAt.unique (h.congr_of_eventuallyEq hinv.symm)
  exact congrArg (fun B : Vec (Fin n) →L[ℝ] ℝ => B w) he

theorem crossChartTangentLiftBase {n : ℕ} (L M : LocalL n) (a : Vec (Fin n) → Vec (Fin n))
    (q v w : Vec (Fin n))
    (hA : ContDiffAt ℝ ∞ a q)
    (hs : DifferentiableAt ℝ (fun z => L z v) q)
    (ht : DifferentiableAt ℝ (Function.uncurry M) (a q,fderiv ℝ a q v))
    (hinv : (fun z => M (a z) (fderiv ℝ a z v)) =ᶠ[nhds q] (fun z => L z v)) :
    localBaseDerivative L q v w =
      localBaseDerivative M (a q) (fderiv ℝ a q v) (fderiv ℝ a q w)+
      localMomentum M (a q) (fderiv ℝ a q v)
        (((fderiv ℝ (fderiv ℝ a) q) w) v) := by
  have hline : HasDerivAt (fun t : ℝ => q+t • w) w 0 := affineHasDerivAt q w 0
  have ha : HasDerivAt (fun t : ℝ => a (q+t • w)) (fderiv ℝ a q w) 0 := by
    simpa using (hA.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hline (by simp)
  have hd := (hA.fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hline (by simp)
  have hb : HasDerivAt (fun t : ℝ => fderiv ℝ a (q+t • w) v)
      (((fderiv ℝ (fderiv ℝ a) q) w) v) 0 := by
    simpa using hd.clm_apply (hasDerivAt_const (0:ℝ) v)
  have h0 : DifferentiableAt ℝ (Function.uncurry M)
      (a (q+(0:ℝ) • w),fderiv ℝ a (q+(0:ℝ) • w) v) := by simpa using ht
  have h := localLagrangeProductDerivative M _ _ 0 _ _ ha hb h0
  have hc : ContinuousAt (fun t : ℝ => q+t • w) 0 := hline.continuousAt
  have he : (fun t : ℝ => M (a (q+t • w)) (fderiv ℝ a (q+t • w) v)) =ᶠ[nhds 0]
      (fun t => L (q+t • w) v) := by
    have hT : Tendsto (fun t : ℝ => q+t • w) (nhds 0) (nhds q) := by simpa using hc.tendsto
    exact hT.eventually hinv
  have hsrc : HasDerivAt (fun t : ℝ => L (q+t • w) v)
      (localBaseDerivative L q v w) 0 := by
    simpa [localBaseDerivative] using hs.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hline (by simp)
  simpa using hsrc.unique (h.congr_of_eventuallyEq he.symm)

theorem crossChartELTransformCancellation {n : ℕ} (L M : LocalL n)
    (a : Vec (Fin n) → Vec (Fin n))
    (q v : ℝ → Vec (Fin n)) (t : ℝ)
    (hA : ContDiffAt ℝ ∞ a (q t))
    (hq : HasDerivAt q (v t) t)
    (P : ℝ → Vec (Fin n) →L[ℝ] ℝ) (Dp : Vec (Fin n) →L[ℝ] ℝ)
    (hP : HasDerivAt P Dp t)
    (hPt : P t=localMomentum M (a (q t)) (fderiv ℝ a (q t) (v t)))
    (hEL : ∀ w, HasDerivAt (fun r => localMomentum L (q r) (v r) w)
      (localBaseDerivative L (q t) (v t) w) t)
    (hPull : ∀ w, (fun r => P r (fderiv ℝ a (q r) w)) =ᶠ[nhds t]
      (fun r => localMomentum L (q r) (v r) w))
    (hBase : ∀ w, localBaseDerivative L (q t) (v t) w=
      localBaseDerivative M (a (q t)) (fderiv ℝ a (q t) (v t)) (fderiv ℝ a (q t) w)+
      P t (((fderiv ℝ (fderiv ℝ a) (q t)) w) (v t)))
    (hsurj : Function.Surjective (fderiv ℝ a (q t))) :
    Dp=localBaseDerivative M (a (q t)) (fderiv ℝ a (q t) (v t)) := by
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
  simp only [Function.comp_apply, map_zero, add_zero] at he
  rw [hPt] at he hb
  rw [hu] at he
  linarith

end
end HomogeneousRanders
