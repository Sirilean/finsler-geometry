import HomogeneousRanders.ActualPhaseCotangentDerivative
import HomogeneousRanders.ActualGlobalKillingMomentum

/-! The actual Killing Wronskian is the momentum of the actual
Lie bracket, with the paper's bracket convention dX₂·X₁−dX₁·X₂.
Differentiate the genuine phase pushforward to compare chart and
ambient brackets; the symmetric chart Hessian cancels. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

def localKillingBracket {n : ℕ} (J K : Vec (Fin n) → Vec (Fin n))
    (q : Vec (Fin n)) : Vec (Fin n) :=
  fderiv ℝ K q (J q)-fderiv ℝ J q (K q)

theorem actualChartKillingWronskian {k n : ℕ}
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (C : SphereChart (QIndex k) n) (e : QVec k) (he : qHerm e e=Q4.one)
    (ξ η : Q4) (hξ : Q4.Imaginary ξ) (huξ : Q4.sqNorm ξ=1)
    (hη : Q4.Imaginary η) (huη : Q4.sqNorm η=1)
    (q v : ℝ → Vec (Fin n)) (t : ℝ)
    (hqt : q t∈C.U) (hvt : v t≠0)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v ((-2:ℝ) • spray (chartEnergy F C) (q t) (v t)) t) :
    let L := chartEnergy F C
    let J := chartPhaseGenerator C e ξ
    let K := chartPhaseGenerator C e η
    let G := gMatrix L (q t) (v t)
    let N := sprayVerticalMatrix L (q t) (v t)
    bilinear G ((fderiv ℝ J (q t) (v t))+matrixAct N (J (q t))) (K (q t))-
      bilinear G (J (q t)) ((fderiv ℝ K (q t) (v t))+matrixAct N (K (q t)))=
    localMomentum L (q t) (v t) (localKillingBracket J K (q t)) := by
  let L := chartEnergy F C
  let J := chartPhaseGenerator C e ξ
  let K := chartPhaseGenerator C e η
  dsimp only
  rw [actualCanonicalWronskianMomentumSkew F C q v t hqt hvt hq hv]
  have h1 := actualPhaseCotangentDerivative F hF C e he ξ hξ huξ (q t) (v t) (K (q t)) hqt hvt
  have h2 := actualPhaseCotangentDerivative F hF C e he η hη huη (q t) (v t) (J (q t)) hqt hvt
  rw [h1,h2,localKillingBracket,map_sub]
  ring

theorem chartKillingPushforwardDerivative {k n : ℕ}
    (C : SphereChart (QIndex k) n) (e : QVec k) (he : qHerm e e=Q4.one)
    (ξ : Q4) (hξ : Q4.Imaginary ξ) (huξ : Q4.sqNorm ξ=1)
    (q w : Vec (Fin n)) (hq : q∈C.U) :
    let J := chartPhaseGenerator C e ξ
    ((fderiv ℝ (fderiv ℝ C.X) q) w) (J q)+
      fderiv ℝ C.X q (fderiv ℝ J q w)=
      qIsotropyField e ξ (fderiv ℝ C.X q w) := by
  let J := chartPhaseGenerator C e ξ
  let A := (spLinear (qIsotropyMatrix e ξ)).toContinuousLinearMap
  let r := fun t : ℝ => q+t • w
  have hrd := affineHasDerivAt q w 0
  have hX := C.smoothX.contDiffAt (C.openU.mem_nhds hq)
  have hX1d : HasFDerivAt C.X (fderiv ℝ C.X q) (r 0) := by
    simp only [r,zero_smul,add_zero]
    exact (hX.differentiableAt (by simp)).hasFDerivAt
  have hX1 := hX1d.comp_hasDerivAt (0:ℝ) hrd
  have hX2d : HasFDerivAt (fderiv ℝ C.X) (fderiv ℝ (fderiv ℝ C.X) q) (r 0) := by
    simp only [r,zero_smul,add_zero]
    exact (hX.fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)).hasFDerivAt
  have hX2 := hX2d.comp_hasDerivAt (0:ℝ) hrd
  have hJd : HasFDerivAt J (fderiv ℝ J q) (r 0) := by
    simp only [r,zero_smul,add_zero]
    exact ((chartPhaseGeneratorSmooth C e ξ q hq).differentiableAt (by simp)).hasFDerivAt
  have hJ := hJd.comp_hasDerivAt (0:ℝ) hrd
  have h1 := hX2.clm_apply hJ
  have h2 := A.hasFDerivAt.comp_hasDerivAt (0:ℝ) hX1
  have hnear : ∀ᶠ t : ℝ in nhds 0, r t∈C.U := hrd.continuousAt.eventually
    (C.openU.mem_nhds (by simpa [r] using hq))
  have hevent : (fun t => A (C.X (r t))) =ᶠ[nhds 0]
      (fun t => fderiv ℝ C.X (r t) (J (r t))) := by
    filter_upwards [hnear] with t ht
    rw [show A (C.X (r t))=qIsotropyField e ξ (C.X (r t)) from
      qIsotropyMatrixAction e ξ _]
    exact (chartPhaseKillingPushforward C e he ξ hξ huξ (r t) ht).symm
  have h := h1.unique (h2.congr_of_eventuallyEq hevent.symm)
  rw [show A (fderiv ℝ C.X q w)=qIsotropyField e ξ (fderiv ℝ C.X q w) from
    qIsotropyMatrixAction e ξ _] at h
  simpa [r] using h

theorem actualChartBracketPushforward {k n : ℕ}
    (C : SphereChart (QIndex k) n) (e : QVec k) (he : qHerm e e=Q4.one)
    (ξ η : Q4) (hξ : Q4.Imaginary ξ) (huξ : Q4.sqNorm ξ=1)
    (hη : Q4.Imaginary η) (huη : Q4.sqNorm η=1)
    (q : Vec (Fin n)) (hq : q∈C.U) :
    fderiv ℝ C.X q (localKillingBracket (chartPhaseGenerator C e ξ) (chartPhaseGenerator C e η) q)=
    qIsotropyField e η (qIsotropyField e ξ (C.X q))-
      qIsotropyField e ξ (qIsotropyField e η (C.X q)) := by
  let J := chartPhaseGenerator C e ξ
  let K := chartPhaseGenerator C e η
  have h1 := chartKillingPushforwardDerivative C e he η hη huη q (J q) hq
  have h2 := chartKillingPushforwardDerivative C e he ξ hξ huξ q (K q) hq
  have hX := C.smoothX.contDiffAt (C.openU.mem_nhds hq)
  have hsym := (hX.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))).isSymmSndFDerivAt (by simp) (J q) (K q)
  have hp1 := chartPhaseKillingPushforward C e he ξ hξ huξ q hq
  have hp2 := chartPhaseKillingPushforward C e he η hη huη q hq
  change fderiv ℝ C.X q (fderiv ℝ K q (J q)-fderiv ℝ J q (K q))=_
  rw [map_sub]
  change fderiv ℝ C.X q (J q) = _ at hp1
  change fderiv ℝ C.X q (K q) = _ at hp2
  rw [←hp1,←hp2,←h1,←h2,hsym]
  abel

end
end HomogeneousRanders
