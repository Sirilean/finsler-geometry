import HomogeneousRanders.ActualWeakRoundAngleBound

/-! For every actual navigation path of F-length s, removing
the wind at its actual cumulative clock gives a round path
with round speed equal to F speed. The weak partition angle
bound therefore gives acos(<x,R(-s)y>) ≤ s. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Set Filter Topology MeasureTheory
variable {n : ℕ}

private theorem navigationVelocityContinuous65
    (A : CWMatrix n) (b : ℝ)
    {x y : Vec (Fin (n+1))} (p : PiecewiseCurve x y)
    (τ : ℝ → ℝ) (hτC : ContinuousOn τ (Icc (0:ℝ) 1))
    (W : Fin (p.partitionCount+1) → ℝ → Vec (Fin (n+1)))
    (hWC : ∀ i, ContinuousOn (W i) (Icc (p.partition i.castSucc) (p.partition i.succ)))
    (i : Fin (p.partitionCount+1)) :
    ContinuousOn (fun t =>     actualNavigationRotation A b (-τ t)
      (W i t-(actualNavigationContinuousPhase A b (p.γ t,W i t)) • ambientAct A (p.γ t))) (Icc (p.partition i.castSucc) (p.partition i.succ)) := by
  have hsub : Icc (p.partition i.castSucc) (p.partition i.succ)⊆Icc (0:ℝ) 1 :=
    fun t ht=>⟨(actualPiecewisePartitionBounds p i.castSucc).1.trans ht.1,
      ht.2.trans (actualPiecewisePartitionBounds p i.succ).2⟩
  have hγ := p.continuous.mono hsub
  have hw : ContinuousOn (W i) _ := hWC i
  have hc : ContinuousOn (fun t => actualNavigationContinuousPhase A b (p.γ t,W i t)) (Icc (p.partition i.castSucc) (p.partition i.succ)) := by
    simpa only [Function.comp_def] using (actualNavigationContinuousPhase_continuous A b).comp_continuousOn (hγ.prodMk hw)
  have hAγ : ContinuousOn (fun t => ambientAct A (p.γ t)) (Icc (p.partition i.castSucc) (p.partition i.succ)) := by
    unfold ambientAct
    fun_prop
  have hvel := hw.sub (hc.smul hAγ)
  simpa only [Function.comp_def] using (actualNavigationRotationJointSmooth A b).continuous.comp_continuousOn ((hτC.mono hsub).neg.prodMk hvel)

private theorem navigationVelocityDerivative65
    (F : SphereMetric (Fin (n+1))) (A : CWMatrix n) (b : ℝ)
    (hA : Skew A) (hb : ConstantLength A b) (hb0 : 0≤b) (hb1 : b<1)
    (hNav : NavigationSupport F.F A)
    {x y : Vec (Fin (n+1))} (p : PiecewiseCurve x y)
    (τ : ℝ → ℝ)
    (hτD : ∀ i : Fin (p.partitionCount+1), ∀ t ∈ Ioo (p.partition i.castSucc) (p.partition i.succ),
      HasDerivAt τ (F.F (p.γ t) (deriv p.γ t)) t)
    (W : Fin (p.partitionCount+1) → ℝ → Vec (Fin (n+1)))
    (hWE : ∀ i, ∀ t ∈ Ioo (p.partition i.castSucc) (p.partition i.succ), W i t = deriv p.γ t)
    (i : Fin (p.partitionCount+1)) (t : ℝ) (ht : t ∈ Ioo (p.partition i.castSucc) (p.partition i.succ)) :
    HasDerivAt (fun t => actualNavigationRotation A b (-τ t) (p.γ t)) (    actualNavigationRotation A b (-τ t)
      (W i t-(actualNavigationContinuousPhase A b (p.γ t,W i t)) • ambientAct A (p.γ t))) t := by
  have ht' : t∈Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_lt (actualPiecewisePartitionBounds p i.castSucc).1 ht.1,
      lt_of_lt_of_le ht.2 (actualPiecewisePartitionBounds p i.succ).2⟩
  have hτ := hτD i t ht
  have hd := actualNavigationMovingRotationDerivative A b hA hb τ p.γ t _ _ hτ
    (actualPiecewiseInteriorDifferentiable p i t ht).hasDerivAt
  have he : W i t=deriv p.γ t := hWE i t ht
  rw [he,actualNavigationContinuousPhase_eq F A b hA hb hb0 hb1 hNav _ _
    (p.staysOnSphere t ⟨ht'.1.le,ht'.2.le⟩) (actualPiecewiseCurveInteriorTangent p t ht')]
  exact hd

private theorem navigationClockBound65
    (F : SphereMetric (Fin (n+1))) (A : CWMatrix n) (b : ℝ)
    (hA : Skew A) (hb : ConstantLength A b) (hb0 : 0≤b) (hb1 : b<1)
    (hNav : NavigationSupport F.F A)
    {x y : Vec (Fin (n+1))} (p : PiecewiseCurve x y)
    (τ : ℝ → ℝ) (hτC : ContinuousOn τ (Icc (0:ℝ) 1))
    (hτD : ∀ i : Fin (p.partitionCount+1), ∀ t ∈ Ioo (p.partition i.castSucc) (p.partition i.succ),
      HasDerivAt τ (F.F (p.γ t) (deriv p.γ t)) t)
    (hτ0 : τ 0 = 0) (hτ1 : τ 1 = curveLength F p)
    (W : Fin (p.partitionCount+1) → ℝ → Vec (Fin (n+1)))
    (hWC : ∀ i, ContinuousOn (W i) (Icc (p.partition i.castSucc) (p.partition i.succ)))
    (hWE : ∀ i, ∀ t ∈ Ioo (p.partition i.castSucc) (p.partition i.succ), W i t = deriv p.γ t) :
    Real.arccos (dot x (actualNavigationRotation A b (-(curveLength F p)) y))≤curveLength F p := by
  let δ := fun t=>actualNavigationRotation A b (-τ t) (p.γ t)
  let speed := fun t=>F.F (p.γ t) (deriv p.γ t)
  have hδC : ContinuousOn δ (Icc (0:ℝ) 1) := by
    unfold δ
    simpa only [Function.comp_def] using (actualNavigationRotationJointSmooth A b).continuous.comp_continuousOn (hτC.neg.prodMk p.continuous)
  have hδS (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : OnSphere (δ t) :=
    (actualNavigationRotationDot A b hA hb (-τ t) (p.γ t) (p.γ t)).trans (p.staysOnSphere t ht)
  classical
  let V (i : Fin (p.partitionCount+1)) (t : ℝ) :=
    actualNavigationRotation A b (-τ t)
      (W i t-(actualNavigationContinuousPhase A b (p.γ t,W i t)) • ambientAct A (p.γ t))
  have hVC := navigationVelocityContinuous65 A b p τ hτC W hWC
  have hVD := navigationVelocityDerivative65 F A b hA hb hb0 hb1 hNav p τ hτD W hWE
  have hspeed (i : Fin (p.partitionCount+1)) (t : ℝ)
      (ht : t∈Ioo (p.partition i.castSucc) (p.partition i.succ)) :
      roundLength (V i t)≤speed t := by
    have ht' : t∈Ioo (0:ℝ) 1 :=
      ⟨lt_of_le_of_lt (actualPiecewisePartitionBounds p i.castSucc).1 ht.1,
        lt_of_lt_of_le ht.2 (actualPiecewisePartitionBounds p i.succ).2⟩
    have hτ := hτD i t ht
    have hs := actualNavigationMovingRotationSpeed F A b hA hb hNav τ p.γ t hτ
      (actualPiecewiseInteriorDifferentiable p i t ht)
      (p.staysOnSphere t ⟨ht'.1.le,ht'.2.le⟩) (actualPiecewiseCurveInteriorTangent p t ht')
    dsimp only at hs
    exact ((congrArg roundLength (hVD i t ht).deriv.symm).trans hs.2).le
  have h := actualWeakRoundAngleBound p δ hδC hδS V hVC hVD speed
    (actualNavigationPathAdjacentSpeedIntegrable F A b hA hb hb0 hb1 hNav p) hspeed
  have hδ0 : δ 0=x := by
    change actualNavigationRotation A b (-(τ 0)) (p.γ 0)=x
    rw [hτ0,neg_zero,actualNavigationRotationZero,p.start]
  have hδ1 : δ 1=actualNavigationRotation A b (-(curveLength F p)) y := by
    change actualNavigationRotation A b (-(τ 1)) (p.γ 1)=_
    rw [hτ1,p.finish]
  rw [hδ0,hδ1] at h
  exact h

theorem actualNavigationPathLower
    (F : SphereMetric (Fin (n+1))) (A : CWMatrix n) (b : ℝ)
    (hA : Skew A) (hb : ConstantLength A b) (hb0 : 0≤b) (hb1 : b<1)
    (hNav : NavigationSupport F.F A)
    {x y : Vec (Fin (n+1))} (p : PiecewiseCurve x y) :
    Real.arccos (dot x (actualNavigationRotation A b (-(curveLength F p)) y))≤curveLength F p := by
  have hτC := actualNavigationPathClockContinuous F A b hA hb hb0 hb1 hNav p
  have hτD := actualNavigationPathClockDerivative F A b hA hb hb0 hb1 hNav p
  obtain ⟨hτ0,hτ1⟩ := actualNavigationPathClockEndpoints F p
  classical
  choose W hWC hWE using (fun i => actualPiecewiseAdjacentDerivativeRepresentative p i)
  exact navigationClockBound65 F A b hA hb hb0 hb1 hNav p (actualNavigationPathClock F p)
    hτC hτD hτ0 hτ1 W hWC hWE

end
end HomogeneousRanders
