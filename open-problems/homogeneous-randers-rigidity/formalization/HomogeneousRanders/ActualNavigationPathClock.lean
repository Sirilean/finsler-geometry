import HomogeneousRanders.ActualNavigationMovingRotation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Original navigation norm, including its zero section, has
a continuous explicit phase expression on tangent states.
Thus the actual cumulative F-length clock is continuous on
the complete path interval and differentiable on every open
partition piece, with derivative the original F speed. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Set Filter Topology MeasureTheory
variable {n : ℕ}

def actualNavigationContinuousPhase (A : CWMatrix n) (b : ℝ)
    (z : Vec (Fin (n+1))×Vec (Fin (n+1))) : ℝ :=
  (Real.sqrt ((1-b^2)*dot z.2 z.2+(dot (ambientAct A z.1) z.2)^2)-
    dot (ambientAct A z.1) z.2)/(1-b^2)

theorem actualNavigationContinuousPhase_continuous (A : CWMatrix n) (b : ℝ) :
    Continuous (actualNavigationContinuousPhase A b) := by
  unfold actualNavigationContinuousPhase ambientAct dot
  fun_prop

theorem actualNavigationContinuousPhase_eq (F : SphereMetric (Fin (n+1)))
    (A : CWMatrix n) (b : ℝ) (hA : Skew A) (hb : ConstantLength A b)
    (hb0 : 0≤b) (hb1 : b<1) (hNav : NavigationSupport F.F A)
    (x y : Vec (Fin (n+1))) (hx : OnSphere x) (hy : Tangent x y) :
    actualNavigationContinuousPhase A b (x,y)=F.F x y := by
  have hwind : dot (ambientAct A x) (ambientAct A x)=b^2 := by
    rw [navigationWindLengthPairing A b hb,show dot x x=1 from hx,mul_one]
  have hb2 : b^2<1 := by nlinarith
  have h := actualNavigationRandersNorm F x (ambientAct A x) hx
    (actualNavigationWindTangent A hA x) (by rw [hwind];exact hb2)
    (fun p hp=>hNav x p hx hp) y hy
  rw [hwind] at h
  exact h.symm

def actualNavigationPathClock (F : SphereMetric (Fin (n+1))) {x y : Vec (Fin (n+1))}
    (p : PiecewiseCurve x y) (t : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..t,F.F (p.γ s) (deriv p.γ s)

theorem actualNavigationPathAdjacentSpeedIntegrable
    (F : SphereMetric (Fin (n+1))) (A : CWMatrix n) (b : ℝ)
    (hA : Skew A) (hb : ConstantLength A b) (hb0 : 0≤b) (hb1 : b<1)
    (hNav : NavigationSupport F.F A) {x y : Vec (Fin (n+1))}
    (p : PiecewiseCurve x y) (i : Fin (p.partitionCount+1)) :
    IntervalIntegrable (fun t=>F.F (p.γ t) (deriv p.γ t)) volume
      (p.partition i.castSucc) (p.partition i.succ) := by
  obtain ⟨w,hw,he⟩ := actualPiecewiseAdjacentDerivativeRepresentative p i
  have hcont := (actualNavigationContinuousPhase_continuous A b).comp_continuousOn
    ((p.differentiablePieces i).continuousOn.prodMk hw)
  apply actualIntervalIntegrableFromRepresentative (actualPiecewiseAdjacentLT p i)
    (fun t=>F.F (p.γ t) (deriv p.γ t))
    (fun t=>actualNavigationContinuousPhase A b (p.γ t,w t)) hcont
  intro t ht
  have hti : t∈Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_lt (actualPiecewisePartitionBounds p i.castSucc).1 ht.1,
      lt_of_lt_of_le ht.2 (actualPiecewisePartitionBounds p i.succ).2⟩
  rw [he t ht,actualNavigationContinuousPhase_eq F A b hA hb hb0 hb1 hNav _ _
    (p.staysOnSphere t ⟨hti.1.le,hti.2.le⟩) (actualPiecewiseCurveInteriorTangent p t hti)]

theorem actualNavigationPathClockIntegrable
    (F : SphereMetric (Fin (n+1))) (A : CWMatrix n) (b : ℝ)
    (hA : Skew A) (hb : ConstantLength A b) (hb0 : 0≤b) (hb1 : b<1)
    (hNav : NavigationSupport F.F A) {x y : Vec (Fin (n+1))}
    (p : PiecewiseCurve x y) :
    IntervalIntegrable (fun t=>F.F (p.γ t) (deriv p.γ t)) volume 0 1 := by
  let g := fun t=>F.F (p.γ t) (deriv p.γ t)
  have hI := actualNavigationPathAdjacentSpeedIntegrable F A b hA hb hb0 hb1 hNav p
  have haux (j : ℕ) (hj : j≤p.partitionCount+1) :
      ∃ i : Fin (p.partitionCount+2),i.val=j ∧
        IntervalIntegrable g volume 0 (p.partition i) := by
    induction j with
    | zero => exact ⟨0,rfl,by rw [p.partitionStart]⟩
    | succ j ih =>
      obtain ⟨i,hi,hint⟩ := ih (by omega)
      let k : Fin (p.partitionCount+1) := ⟨j,by omega⟩
      have hie : i=k.castSucc := Fin.ext hi
      rw [hie] at hint
      exact ⟨k.succ,rfl,hint.trans (hI k)⟩
  obtain ⟨i,hi,hint⟩ := haux (p.partitionCount+1) le_rfl
  have hie : i=Fin.last (p.partitionCount+1) := Fin.ext hi
  rwa [hie,p.partitionEnd] at hint

theorem actualNavigationPathClockContinuous
    (F : SphereMetric (Fin (n+1))) (A : CWMatrix n) (b : ℝ)
    (hA : Skew A) (hb : ConstantLength A b) (hb0 : 0≤b) (hb1 : b<1)
    (hNav : NavigationSupport F.F A) {x y : Vec (Fin (n+1))}
    (p : PiecewiseCurve x y) :
    ContinuousOn (actualNavigationPathClock F p) (Icc (0:ℝ) 1) := by
  have hI := actualNavigationPathClockIntegrable F A b hA hb hb0 hb1 hNav p
  have h := intervalIntegral.continuousOn_primitive_interval' hI
    (show (0:ℝ)∈uIcc 0 1 from left_mem_uIcc)
  simpa [actualNavigationPathClock,uIcc_of_le zero_le_one] using h

theorem actualNavigationPathClockDerivative
    (F : SphereMetric (Fin (n+1))) (A : CWMatrix n) (b : ℝ)
    (hA : Skew A) (hb : ConstantLength A b) (hb0 : 0≤b) (hb1 : b<1)
    (hNav : NavigationSupport F.F A) {x y : Vec (Fin (n+1))}
    (p : PiecewiseCurve x y) (i : Fin (p.partitionCount+1))
    (t : ℝ) (ht : t∈Ioo (p.partition i.castSucc) (p.partition i.succ)) :
    HasDerivAt (actualNavigationPathClock F p) (F.F (p.γ t) (deriv p.γ t)) t := by
  let g := fun s=>F.F (p.γ s) (deriv p.γ s)
  let U := Ioo (p.partition i.castSucc) (p.partition i.succ)
  have hti : t∈Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_lt (actualPiecewisePartitionBounds p i.castSucc).1 ht.1,
      lt_of_lt_of_le ht.2 (actualPiecewisePartitionBounds p i.succ).2⟩
  have hI := actualNavigationPathClockIntegrable F A b hA hb hb0 hb1 hNav p
  have hI' : IntervalIntegrable g volume 0 t := hI.mono_set (by
    rw [uIcc_of_le hti.1.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl hti.2.le)
  obtain ⟨w,hw,he⟩ := actualPiecewiseAdjacentDerivativeRepresentative p i
  have hrep : EqOn g (fun s=>actualNavigationContinuousPhase A b (p.γ s,w s)) U := by
    intro s hs
    have hsi : s∈Ioo (0:ℝ) 1 :=
      ⟨lt_of_le_of_lt (actualPiecewisePartitionBounds p i.castSucc).1 hs.1,
        lt_of_lt_of_le hs.2 (actualPiecewisePartitionBounds p i.succ).2⟩
    change g s=actualNavigationContinuousPhase A b (p.γ s,w s)
    rw [he s hs,actualNavigationContinuousPhase_eq F A b hA hb hb0 hb1 hNav _ _
      (p.staysOnSphere s ⟨hsi.1.le,hsi.2.le⟩) (actualPiecewiseCurveInteriorTangent p s hsi)]
  have hcont : ContinuousOn g U :=
    ((actualNavigationContinuousPhase_continuous A b).comp_continuousOn
      ((p.differentiablePieces i).continuousOn.prodMk hw)).mono Ioo_subset_Icc_self |>.congr hrep
  exact intervalIntegral.integral_hasDerivAt_right hI'
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hcont t ht)
    ((hcont t ht).continuousAt (Ioo_mem_nhds ht.1 ht.2))

theorem actualNavigationPathClockEndpoints
    (F : SphereMetric (Fin (n+1))) {x y : Vec (Fin (n+1))}
    (p : PiecewiseCurve x y) :
    actualNavigationPathClock F p 0=0 ∧
      actualNavigationPathClock F p 1=curveLength F p :=
  ⟨by simp [actualNavigationPathClock],rfl⟩

end
end HomogeneousRanders
