import HomogeneousRanders.ActualSU2LongitudeRate

/-! The exact polar FTC used for the mean identity, with the
actual extremal axis rather than an assumed coordinate pole.
Orthogonal rotation preserves the actual round-length bounds;
the arcsine envelope again proves absolute integrability. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff Interval BigOperators
open Filter Topology Set MeasureTheory

def su2RotatedSupport (F : SphereMetric (QIndex 1)) (e f n : Vec (Fin 3)) (θ z : ℝ) : ℝ :=
  bodySupport F (su2FrameRotation e f n (bodyDirection θ z))

def su2RotatedHeightPartial (F : SphereMetric (QIndex 1)) (e f n : Vec (Fin 3)) (θ z : ℝ) : ℝ :=
  dot (su2BodyGrad F (su2FrameRotation e f n (bodyDirection θ z)))
    (su2FrameRotation e f n (su2BodyHeight θ z))

theorem unitRoundCoordSizeBound (v : Vec (Fin 3)) (hv : dot v v=1) :
    coordSize v≤3 := by
  have he : v 0^2+v 1^2+v 2^2=1 := by simpa [dot,Fin.sum_univ_succ,pow_two,add_assoc] using hv
  have h0 : |v 0|≤1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (v 1),sq_nonneg (v 2)],
    by nlinarith [sq_nonneg (v 1),sq_nonneg (v 2)]⟩
  have h1 : |v 1|≤1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (v 0),sq_nonneg (v 2)],
    by nlinarith [sq_nonneg (v 0),sq_nonneg (v 2)]⟩
  have h2 : |v 2|≤1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)],
    by nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]⟩
  simp [coordSize,Fin.sum_univ_succ]
  linarith

theorem rotatedHeightCoordBound (e f n : Vec (Fin 3))
    (he : dot e e=1) (hf : dot f f=1) (hn : dot n n=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0)
    (θ z : ℝ) (hz : -1<z) (hz' : z<1) :
    coordSize (su2FrameRotation e f n (su2BodyHeight θ z))≤3/Real.sqrt (1-z^2) := by
  let r := Real.sqrt (1-z^2)
  let R := su2FrameRotation e f n
  have hr : 0<r := Real.sqrt_pos.mpr (by nlinarith)
  let v := R (r • su2BodyHeight θ z)
  have hv : dot v v=1 := (su2FrameRotationPair e f n he hf hn hef hne hnf _ _).trans
    (su2NormalizedCoordinateUnits θ z hz hz').2
  have hcoords := unitRoundCoordSizeBound v hv
  have heq : coordSize v=r*coordSize (R (su2BodyHeight θ z)) := by
    unfold v
    rw [map_smul]
    simp [coordSize,abs_mul,abs_of_pos hr,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [heq] at hcoords
  exact (le_div_iff₀ hr).mpr (by linarith)

theorem actualSU2RotatedHeightBound (F : SphereMetric (QIndex 1))
    (e f n : Vec (Fin 3))
    (he : dot e e=1) (hf : dot f f=1) (hn : dot n n=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0) :
    ∃ M : ℝ, 0≤M ∧ ∀ θ z, -1<z → z<1 →
      |su2RotatedHeightPartial F e f n θ z|≤M*(Real.sqrt (1-z^2))⁻¹ := by
  obtain ⟨C,hC,hbound⟩ := su2BodyGradBound F
  refine ⟨3*C,by positivity,?_⟩
  intro θ z hz hz'
  let v := su2FrameRotation e f n (bodyDirection θ z)
  let w := su2FrameRotation e f n (su2BodyHeight θ z)
  have hv : dot v v=1 := (su2FrameRotationPair e f n he hf hn hef hne hnf _ _).trans
    (su2BodyDirectionUnit θ z hz hz')
  calc
    _ ≤ ‖su2BodyGrad F v‖*coordSize w := dotIncrementBound _ _
    _ ≤ C*(3/Real.sqrt (1-z^2)) :=
      mul_le_mul (hbound v hv) (rotatedHeightCoordBound e f n he hf hn hef hne hnf θ z hz hz')
        (coordSizeNonnegative _) hC
    _ = _ := by ring

theorem actualSU2RotatedPartialContinuousInterior (F : SphereMetric (QIndex 1))
    (e f n : Vec (Fin 3)) (he : dot e e=1) (hf : dot f f=1) (hn : dot n n=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0) (θ : ℝ) :
    ContinuousOn (su2RotatedHeightPartial F e f n θ) (Ioo (-1:ℝ) 1) := by
  intro z hz
  let R := (su2FrameRotation e f n).toContinuousLinearMap
  have hv : dot (R (bodyDirection θ z)) (R (bodyDirection θ z))=1 :=
    (su2FrameRotationPair e f n he hf hn hef hne hnf _ _).trans
      (su2BodyDirectionUnit θ z hz.1 hz.2)
  have hS := actualSU2BodySupportSmooth F _ hv
  have hg : ContDiffAt ℝ ∞ (su2BodyGrad F) (R (bodyDirection θ z)) :=
    (roundGradientLinear (ι:=Fin 3)).toContinuousLinearMap.contDiff.contDiffAt.comp _
      (hS.fderiv_right (by simp))
  have hd : Continuous (fun b => R (bodyDirection θ b)) := R.continuous.comp
    (by apply continuous_pi;intro i;fin_cases i <;> simp [bodyDirection] <;> fun_prop)
  have hw : ContinuousAt (fun b => R (su2BodyHeight θ b)) z :=
    R.continuous.continuousAt.comp (su2BodyHeightSecondDerivative θ z hz.1 hz.2).continuousAt
  have hG := hg.continuousAt.comp (f := fun b => R (bodyDirection θ b)) (hd.continuousAt (x := z))
  unfold su2RotatedHeightPartial dot
  have h := continuousAt_pi.mp hG
  have h' := continuousAt_pi.mp hw
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  exact (((h 0).mul (h' 0)).add (((h 1).mul (h' 1)).add ((h 2).mul (h' 2)))).continuousWithinAt

theorem actualSU2RotatedSupportContinuousHeight (F : SphereMetric (QIndex 1))
    (e f n : Vec (Fin 3)) (he : dot e e=1) (hf : dot f f=1) (hn : dot n n=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0) (θ : ℝ) :
    ContinuousOn (su2RotatedSupport F e f n θ) (Icc (-1:ℝ) 1) := by
  let R := (su2FrameRotation e f n).toContinuousLinearMap
  have hd : Continuous (fun b => R (bodyDirection θ b)) := R.continuous.comp
    (by apply continuous_pi;intro i;fin_cases i <;> simp [bodyDirection] <;> fun_prop)
  intro z hz
  have hv : dot (R (bodyDirection θ z)) (R (bodyDirection θ z))=1 :=
    (su2FrameRotationPair e f n he hf hn hef hne hnf _ _).trans
      (su2BodyDirectionUnitClosed θ z hz.1 hz.2)
  exact ((actualSU2BodySupportSmooth F _ hv).continuousAt.comp (f := fun b => R (bodyDirection θ b)) (hd.continuousAt (x := z))).continuousWithinAt

theorem actualSU2RotatedPolarHeightIntegrals (F : SphereMetric (QIndex 1))
    (e f n : Vec (Fin 3))
    (he : dot e e=1) (hf : dot f f=1) (hn : dot n n=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0)
    (θ : ℝ) :
    (∫ z in (-1:ℝ)..1, su2RotatedHeightPartial F e f n θ z)=
      bodySupport F n-bodySupport F (-n) ∧
    (∫ z in (-1:ℝ)..1, su2RotatedSupport F e f n θ z*
      su2RotatedHeightPartial F e f n θ z)=
      ((bodySupport F n)^2-(bodySupport F (-n))^2)/2 := by
  let H := su2RotatedSupport F e f n θ
  let hz := su2RotatedHeightPartial F e f n θ
  obtain ⟨M,hM,hbound⟩ := actualSU2RotatedHeightBound F e f n he hf hn hef hne hnf
  have hC := actualSU2RotatedPartialContinuousInterior F e f n he hf hn hef hne hnf θ
  have hH := actualSU2RotatedSupportContinuousHeight F e f n he hf hn hef hne hnf θ
  change ContinuousOn H (Icc (-1:ℝ) 1) at hH
  obtain ⟨C,hCp,hCb⟩ := actualSU2SupportBound F
  have hhB : ∀ z∈Icc (-1:ℝ) 1, |H z|≤C := by
    intro z h
    exact hCb _ ((su2FrameRotationPair e f n he hf hn hef hne hnf _ _).trans
      (su2BodyDirectionUnitClosed θ z h.1 h.2))
  have hI : IntervalIntegrable hz volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1:ℝ)≤1)]
    have hE := arcsineEnvelopeIntegrable.const_mul M
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1:ℝ)≤1)] at hE
    apply hE.mono' (hC.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z h
    rw [Real.norm_eq_abs]
    exact hbound θ z h.1 h.2
  have hIh : IntervalIntegrable (fun z => H z*hz z) volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1:ℝ)≤1)]
    have hE := arcsineEnvelopeIntegrable.const_mul (C*M)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1:ℝ)≤1)] at hE
    apply hE.mono' (((hH.mono Ioo_subset_Icc_self).mul hC).aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z h
    rw [Real.norm_eq_abs,abs_mul]
    calc
      _ ≤ C*(M*(Real.sqrt (1-z^2))⁻¹) :=
        mul_le_mul (hhB z ⟨h.1.le,h.2.le⟩) (hbound θ z h.1 h.2) (abs_nonneg _) hCp
      _ = _ := by ring
  have hd : ∀ z∈Ioo (-1:ℝ) 1, HasDerivAt H (hz z) z :=
    fun z h => su2ActualRotatedHeightDerivative F e f n he hf hn hef hne hnf θ z h.1 h.2
  have h0 := (hH (-1) (show (-1:ℝ)∈Icc (-1:ℝ) 1 by norm_num)).mono Ioo_subset_Icc_self
  have h1 := (hH 1 (show (1:ℝ)∈Icc (-1:ℝ) 1 by norm_num)).mono Ioo_subset_Icc_self
  have hs : H (-1)=bodySupport F (-n) := by
    unfold H su2RotatedSupport
    rw [su2BodyDirectionAtSouth,su2FrameRotationSouth]
  have ht : H 1=bodySupport F n := by
    unfold H su2RotatedSupport
    rw [su2BodyDirectionAtNorth,su2FrameRotationNorth]
  have hlo := h0.tendsto
  have hhi := h1.tendsto
  rw [nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (-1:ℝ)<1)] at hlo
  rw [nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (-1:ℝ)<1)] at hhi
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (by norm_num : (-1:ℝ)<1) hd hI hlo hhi
  have hFTC2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (by norm_num : (-1:ℝ)<1) (f:=fun z => (H z)^2/2)
    (fun z h => show HasDerivAt (fun z => (H z)^2/2) (H z*hz z) z from by
      convert ((hd z h).pow 2).div_const 2 using 1; ring)
    hIh ((hlo.pow 2).div_const 2) ((hhi.pow 2).div_const 2)
  rw [hs,ht] at hFTC hFTC2
  exact ⟨hFTC,by rw [hFTC2];ring⟩

end
end HomogeneousRanders
