import HomogeneousRanders.ActualStateRicci
import HomogeneousRanders.ActualNavigationCentralizer

/-! Exact nonnegative index-form algebra in a parallel normal
frame. A genuine Jacobi tensor supplies a symmetric logarithmic
derivative B and Riccati equation. This file proves the Picone
identity and integration consequence; constructing the global
parallel frame and endpoint estimates is separate. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set MeasureTheory
open scoped BigOperators Interval

theorem actualRiccatiPiconeDerivative {n : ℕ}
    (B R : ℝ→Matrix (Fin n) (Fin n) ℝ) (Bd : Matrix (Fin n) (Fin n) ℝ)
    (f : ℝ→Vec (Fin n)) (t : ℝ) (fd : Vec (Fin n))
    (hB : ∀ i j,HasDerivAt (fun r=>B r i j) (Bd i j) t)
    (hf : HasDerivAt f fd t)
    (hSym : (B t).transpose=B t)
    (hRic : Bd+B t*B t+R t=0) :
    HasDerivAt (fun r=>dot (matrixAct (B r) (f r)) (f r))
      (dot fd fd-dot (matrixAct (R t) (f t)) (f t)-
        dot (fd-matrixAct (B t) (f t)) (fd-matrixAct (B t) (f t))) t := by
  have hh := dotCurveDerivativeActual (fun r=>matrixAct (B r) (f r)) f t _ _
    (matrixActCurveDerivative B f t Bd fd hB hf) hf
  have hSymPair : ∀ u v,dot (matrixAct (B t) u) v=dot u (matrixAct (B t) v) := by
    intro u v
    have h := navigationWindDotTranspose (B t) u v
    rw [hSym] at h
    exact h
  have hb : matrixAct Bd (f t)+matrixAct (B t) (matrixAct (B t) (f t))+
      matrixAct (R t) (f t)=0 := by
    have h := congrArg (fun A=>matrixAct A (f t)) hRic
    simpa only [matrixActAddMatrices,matrixActMulActual,show matrixAct (0:Matrix (Fin n) (Fin n) ℝ) (f t)=0 by funext i;simp [matrixAct] ] using h
  have hp := congrArg (fun v=>dot v (f t)) hb
  dsimp only at hp
  rw [dotAddLeft,dotAddLeft,dotSwapActual (matrixAct (B t) (matrixAct (B t) (f t))) (f t),
    ←hSymPair (f t) (matrixAct (B t) (f t))] at hp
  simp only [show dot (0:Vec (Fin n)) (f t)=0 by simp [dot] ] at hp
  convert hh using 1
  rw [dotAddLeft,hSymPair fd (f t),dotSubLeft,dotSubRight,dotSubRight,
    dotSwapActual (matrixAct (B t) (f t)) fd]
  linarith

/-- Exact integral identity even when B is singular at either end:
only the real derivative on the open interval, integrability of
the displayed two functions, and the actual boundary flux limits
are needed. The boundary limits must be proved from the actual
Jacobi tensor, not inferred from the endpoint condition alone. -/
theorem actualRiccatiIndexNonnegative {n : ℕ} (T : ℝ) (hT : 0<T)
    (B R : ℝ→Matrix (Fin n) (Fin n) ℝ) (Bd : ℝ→Matrix (Fin n) (Fin n) ℝ)
    (f fd : ℝ→Vec (Fin n))
    (hB : ∀ t∈Ioo 0 T,∀ i j,HasDerivAt (fun r=>B r i j) (Bd t i j) t)
    (hf : ∀ t∈Ioo 0 T,HasDerivAt f (fd t) t)
    (hSym : ∀ t∈Ioo 0 T,(B t).transpose=B t)
    (hRic : ∀ t∈Ioo 0 T,Bd t+B t*B t+R t=0)
    (hInt1 : IntervalIntegrable (fun t=>dot (fd t) (fd t)-dot (matrixAct (R t) (f t)) (f t)) volume 0 T)
    (hInt2 : IntervalIntegrable (fun t=>dot (fd t-matrixAct (B t) (f t)) (fd t-matrixAct (B t) (f t))) volume 0 T)
    (hL : Tendsto (fun t=>dot (matrixAct (B t) (f t)) (f t)) (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hR : Tendsto (fun t=>dot (matrixAct (B t) (f t)) (f t)) (nhdsWithin T (Iio T)) (nhds 0)) :
    (∫ t in 0..T,dot (fd t) (fd t)-dot (matrixAct (R t) (f t)) (f t))=
    (∫ t in 0..T,dot (fd t-matrixAct (B t) (f t)) (fd t-matrixAct (B t) (f t))) ∧
    0≤∫ t in 0..T,dot (fd t) (fd t)-dot (matrixAct (R t) (f t)) (f t) := by
  let I := fun t=>dot (fd t) (fd t)-dot (matrixAct (R t) (f t)) (f t)
  let Q := fun t=>dot (fd t-matrixAct (B t) (f t)) (fd t-matrixAct (B t) (f t))
  have hD : ∀ t∈Ioo 0 T,HasDerivAt (fun r=>dot (matrixAct (B r) (f r)) (f r)) (I t-Q t) t :=
    fun t ht=>actualRiccatiPiconeDerivative B R (Bd t) f t (fd t) (hB t ht) (hf t ht) (hSym t ht) (hRic t ht)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hT hD (hInt1.sub hInt2) hL hR
  change (∫ t in 0..T,I t-Q t)=0-0 at hFTC
  rw [intervalIntegral.integral_sub hInt1 hInt2,sub_zero] at hFTC
  have he := sub_eq_zero.mp hFTC
  have hn : 0≤∫ t in 0..T,Q t := intervalIntegral.integral_nonneg hT.le (fun t ht=>roundDotSelfNonneg _)
  exact ⟨he,he.symm ▸ hn⟩

end
end HomogeneousRanders
