import HomogeneousRanders.ActualSU2CriticalLongitudeLift

/-! The longitude increment varies continuously with its real
initial cylinder coordinates. A compact time window and a
closed ball inside the nonpolar strip give a uniform modulus
for the actual jointly continuous integrand. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped Interval
open Filter Topology Set MeasureTheory

theorem compactWindowIntegralContinuousOn
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (S : Set E) (hS : IsOpen S) (g : ℝ×E → ℝ) (T : ℝ) (hT : 0<T)
    (hg : ContinuousOn g (Icc (0:ℝ) T ×ˢ S)) :
    ContinuousOn (fun x => ∫ t in (0:ℝ)..T, g (t,x)) S := by
  intro x hx
  obtain ⟨r,hr,hrS⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds hx)
  let K := Metric.closedBall x (r/2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKS : K⊆S := by
    intro y hy
    apply hrS
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (by linarith))
  have hprod : IsCompact (Icc (0:ℝ) T ×ˢ K) := isCompact_Icc.prod hK
  have hgc : ContinuousOn g (Icc (0:ℝ) T ×ˢ K) := hg.mono (by intro z hz;exact ⟨hz.1,hKS hz.2⟩)
  have huc := hprod.uniformContinuousOn_of_continuous hgc
  have hIx : ∀ y∈S, IntervalIntegrable (fun t => g (t,y)) volume 0 T := by
    intro y hy
    apply ContinuousOn.intervalIntegrable_of_Icc hT.le
    apply hg.comp
    · exact ((continuous_id.prodMk continuous_const).continuousOn)
    · intro t ht
      exact ⟨ht,hy⟩
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  let η := ε/(2*T)
  have hη : 0<η := by positivity
  obtain ⟨d,hd,hdu⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  let δ := min (r/2) d
  have hδ : 0<δ := lt_min (by positivity) hd
  refine ⟨δ,hδ,?_⟩
  intro y hy hy'
  have hyK : y∈K := Metric.mem_closedBall.mpr
    (le_of_lt (hy'.trans_le (min_le_left _ _)))
  have hxK : x∈K := Metric.mem_closedBall_self (by positivity)
  have hbd : ∀ t∈uIcc (0:ℝ) T, ‖g (t,y)-g (t,x)‖≤η := by
    intro t ht
    have ht' : t∈Icc (0:ℝ) T := by simpa [uIcc_of_le hT.le] using ht
    have hdist : dist (t,y) (t,x)<d := by
      change max (dist t t) (dist y x)<d
      rw [dist_self,max_eq_right dist_nonneg]
      exact hy'.trans_le (min_le_right _ _)
    exact le_of_lt (by rw [←dist_eq_norm];exact hdu _ ⟨ht',hyK⟩ _ ⟨ht',hxK⟩ hdist)
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=T) (C:=η) (f:=fun t=>g (t,y)-g (t,x)) (fun t ht => hbd t (uIoc_subset_uIcc ht))
  rw [intervalIntegral.integral_sub (hIx y hy) (hIx x hx),←dist_eq_norm,
    sub_zero,abs_of_pos hT] at hI
  exact hI.trans_lt (by unfold η;field_simp [ne_of_gt hT];linarith)

open Classical in
def su2CriticalAxisPlaneIntegrand (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (e f n : Vec (Fin 3)) (he : dot e e=1) (hf : dot f f=1) (hn : dot n n=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0)
    (p : ℝ×(ℝ×ℝ)) : ℝ :=
  if hp : p.2∈su2HamiltonCylinderStrip then
    -2*su2RotatedHeightRead F e f n
      (actualSU2BodyFlow F hF hAtlas p.1 (su2RotatedBodyPoint e f n he hf hn hef hne hnf p.2 hp)).val
  else 0

theorem actualSU2CriticalPlaneIntegrandContinuous (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (e f n : Vec (Fin 3)) (he : dot e e=1) (hf : dot f f=1) (hn : dot n n=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0)
    (hor : su2BodyCross e f=n)
    (hcrit : su2BodySphericalGrad F n=0) (hcrit' : su2BodySphericalGrad F (-n)=0) :
    ContinuousOn (su2CriticalAxisPlaneIntegrand F hF hAtlas e f n he hf hn hef hne hnf)
      (Icc (0:ℝ) Real.pi ×ˢ su2HamiltonCylinderStrip) := by
  let S := su2HamiltonCylinderStrip
  let R := (su2FrameRotation e f n).toContinuousLinearMap
  let I := (su2FrameInverse e f n).toContinuousLinearMap
  let b := fun p : S => su2RotatedBodyPoint e f n he hf hn hef hne hnf p.val p.property
  have hb : Continuous b := by
    apply Continuous.subtype_mk
    exact R.continuous.comp (by
      apply continuous_pi
      intro i
      fin_cases i <;> simp [bodyDirection] <;> fun_prop)
  let v := fun p : ℝ×S => (actualSU2BodyFlow F hF hAtlas p.1 (b p.2)).val
  have hv : Continuous v := continuous_subtype_val.comp
    ((su2ActualBodyFlowJointContinuous F hF hAtlas).comp
      (continuous_fst.prodMk (hb.comp continuous_snd)))
  let q := fun p : ℝ×S => I (v p)
  have hqC : Continuous q := I.continuous.comp hv
  have hq : ∀ p : ℝ×S, dot (q p) (q p)=1 ∧ -1<q p 2 ∧ q p 2<1 :=
    fun p => actualSU2CriticalAxisOrbitNonpolar F hF hAtlas e f n he hf hn hef hne hnf hor
      hcrit hcrit' p.2.val p.2.property p.1
  have hG : Continuous (fun p : ℝ×S => su2BodyGrad F (v p)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have h := actualSU2BodySupportSmooth F (v p)
      (actualSU2BodyFlow F hF hAtlas p.1 (b p.2)).property
    have hg : ContDiffAt ℝ (⊤ : ℕ∞) (su2BodyGrad F) (v p) :=
      (roundGradientLinear (ι:=Fin 3)).toContinuousLinearMap.contDiff.contDiffAt.comp _
        (h.fderiv_right (by simp))
    exact hg.continuousAt.comp hv.continuousAt
  have hW : Continuous (fun p => R (su2RotatedHeightVector (q p))) := by
    apply R.continuous.comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact (((continuous_apply (2:Fin 3)).comp hqC).neg.mul
        ((continuous_apply (0:Fin 3)).comp hqC)).div
          (continuous_const.sub (((continuous_apply (2:Fin 3)).comp hqC).pow 2))
          (fun p => by nlinarith [(hq p).2.1,(hq p).2.2])
    · exact (((continuous_apply (2:Fin 3)).comp hqC).neg.mul
        ((continuous_apply (1:Fin 3)).comp hqC)).div
          (continuous_const.sub (((continuous_apply (2:Fin 3)).comp hqC).pow 2))
          (fun p => by nlinarith [(hq p).2.1,(hq p).2.2])
    · exact continuous_const
  have hC : Continuous (fun p : ℝ×S => -2*dot (su2BodyGrad F (v p)) (R (su2RotatedHeightVector (q p)))) := by
    unfold dot
    exact continuous_const.mul (continuous_finset_sum _ (fun i hi =>
      ((continuous_apply i).comp hG).mul ((continuous_apply i).comp hW)))
  let T := Icc (0:ℝ) Real.pi ×ˢ S
  let j := fun p : T => (p.val.1, (⟨p.val.2,p.property.2⟩ : S))
  have hj : Continuous j := by
    exact (show Continuous (fun p : T => p.val.1) by fun_prop).prodMk (show Continuous (fun p : T => (⟨p.val.2,p.property.2⟩ : S)) by fun_prop)
  rw [continuousOn_iff_continuous_restrict]
  have hfun : (fun p : T => su2CriticalAxisPlaneIntegrand F hF hAtlas e f n he hf hn hef hne hnf p.val)=
      (fun p : T => -2*dot (su2BodyGrad F (v (j p))) (R (su2RotatedHeightVector (q (j p))))) := by
    funext p
    unfold su2CriticalAxisPlaneIntegrand
    rw [dif_pos (show p.val.2 ∈ su2HamiltonCylinderStrip from p.property.2)]
    rfl
  exact (show Continuous (fun p : T => su2CriticalAxisPlaneIntegrand F hF hAtlas e f n he hf hn hef hne hnf p.val) from hfun.symm ▸ (hC.comp hj))


theorem actualSU2CriticalAxisIncrementContinuous (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (e f n : Vec (Fin 3)) (he : dot e e=1) (hf : dot f f=1) (hn : dot n n=1)
    (hef : dot e f=0) (hne : dot n e=0) (hnf : dot n f=0)
    (hor : su2BodyCross e f=n)
    (hcrit : su2BodySphericalGrad F n=0) (hcrit' : su2BodySphericalGrad F (-n)=0) :
    ContinuousOn (fun p => ∫ t in (0:ℝ)..Real.pi,
      su2CriticalAxisPlaneIntegrand F hF hAtlas e f n he hf hn hef hne hnf (t,p))
      su2HamiltonCylinderStrip := by
  have hS : IsOpen su2HamiltonCylinderStrip := isOpen_Ioo.preimage continuous_snd
  exact compactWindowIntegralContinuousOn _ hS _ Real.pi Real.pi_pos
    (actualSU2CriticalPlaneIntegrandContinuous F hF hAtlas e f n he hf hn hef hne hnf hor hcrit hcrit')

end
end HomogeneousRanders
