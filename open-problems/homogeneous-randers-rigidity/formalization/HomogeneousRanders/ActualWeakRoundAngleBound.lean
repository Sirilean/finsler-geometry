import HomogeneousRanders.ActualNavigationPathClock

/-! The regularized angle proof only needs continuous paths,
their genuine derivatives on open partition pieces, continuous
piece derivative representatives and an integrable speed bound.
This is precisely the moving navigation path situation. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Set Filter Topology MeasureTheory
variable {n : ℕ}

theorem actualWeakRoundRegularizedAngleBound
    {x y : Vec (Fin (n+1))} (p : PiecewiseCurve x y)
    (δ : ℝ→Vec (Fin (n+1))) (hδC : ContinuousOn δ (Icc (0:ℝ) 1))
    (hδS : ∀ t∈Icc (0:ℝ) 1,OnSphere (δ t))
    (V : Fin (p.partitionCount+1)→ℝ→Vec (Fin (n+1)))
    (hVC : ∀ i,ContinuousOn (V i) (Icc (p.partition i.castSucc) (p.partition i.succ)))
    (hVD : ∀ i,∀ t∈Ioo (p.partition i.castSucc) (p.partition i.succ),HasDerivAt δ (V i t) t)
    (speed : ℝ→ℝ)
    (hI : ∀ i : Fin (p.partitionCount+1),IntervalIntegrable speed volume (p.partition i.castSucc) (p.partition i.succ))
    (hspeed : ∀ i,∀ t∈Ioo (p.partition i.castSucc) (p.partition i.succ),roundLength (V i t)≤speed t)
    (ρ : ℝ) (hρ0 : 0≤ρ) (hρ1 : ρ<1) :
    Real.arccos (ρ*dot (δ 0) (δ 1))-Real.arccos ρ≤∫ t in (0:ℝ)..1,speed t := by
  let z := δ 0
  have hx : OnSphere z := hδS 0 (by simp)
  let f := fun t=>Real.arccos (ρ*dot z (δ t))
  have hbound (i : Fin (p.partitionCount+1)) :
      f (p.partition i.succ)-f (p.partition i.castSucc)≤
        ∫ t in p.partition i.castSucc..p.partition i.succ,speed t := by
    let a := p.partition i.castSucc
    let b := p.partition i.succ
    have hab : a<b := actualPiecewiseAdjacentLT p i
    have hsub : Icc a b⊆Icc (0:ℝ) 1 :=
      fun t ht=>⟨(actualPiecewisePartitionBounds p i.castSucc).1.trans ht.1,
        ht.2.trans (actualPiecewisePartitionBounds p i.succ).2⟩
    have hcont : ContinuousOn f (Icc a b) := by
      apply Real.continuous_arccos.comp_continuousOn
      have h := (dotCLM z).continuous.comp_continuousOn ((hδC.mono hsub))
      simpa [dotCLM_apply,dotComm] using continuousOn_const.mul h
    let w := V i
    have hw := hVC i
    let g := fun t=> -(1/Real.sqrt (1-(ρ*dot z (δ t))^2))*(ρ*dot z (w t))
    have hD (t : ℝ) (ht : t∈Icc a b) : 0<1-(ρ*dot z (δ t))^2 := by
      have h := actualRoundUnitDotBounds z (δ t) hx (hδS t (hsub ht))
      have h' : -1<ρ*dot z (δ t) ∧ ρ*dot z (δ t)<1 := by
        constructor
        · have hh := mul_le_mul_of_nonneg_left h.1 hρ0;linarith
        · have hh := mul_le_mul_of_nonneg_left h.2 hρ0;linarith
      nlinarith [mul_pos (sub_pos.mpr h'.2) (by linarith [h'.1] : 0<1+ρ*dot z (δ t))]
    have hγ := (hδC.mono hsub)
    have hdot : ContinuousOn (fun t=>dot z (δ t)) (Icc a b) := by
      have hh := (dotCLM z).continuous.comp_continuousOn hγ
      simpa [Function.comp_def,dotCLM_apply,dotComm] using hh
    have hdotw : ContinuousOn (fun t=>dot z (w t)) (Icc a b) := by
      have hh := (dotCLM z).continuous.comp_continuousOn hw
      simpa [Function.comp_def,dotCLM_apply,dotComm] using hh
    have hden : ContinuousOn (fun t=>Real.sqrt (1-(ρ*dot z (δ t))^2)) (Icc a b) :=
      Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub ((continuousOn_const.mul hdot).pow 2))
    have hg : ContinuousOn g (Icc a b) :=
      ((continuousOn_const.div hden (fun t ht=>ne_of_gt (Real.sqrt_pos.2 (hD t ht)))).neg).mul
        (continuousOn_const.mul hdotw)
    have hgi : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab.le
    have hder (t : ℝ) (ht : t∈Ioo a b) : HasDerivAt f (g t) t := by
      unfold g f
      have hd := hVD i t ht
      unfold w
      rw [←hd.deriv]
      exact actualRoundRegularizedAngleDeriv z δ t hd.differentiableAt
        hx (hδS t (hsub (Ioo_subset_Icc_self ht))) ρ hρ0 hρ1
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hcont hder hgi
    rw [←hFTC]
    apply intervalIntegral.integral_mono_on_of_le_Ioo hab.le hgi (hI i)
    intro t ht
    have ht' := hsub (Ioo_subset_Icc_self ht)
    have hti : t∈Ioo (0:ℝ) 1 := ⟨lt_of_le_of_lt (actualPiecewisePartitionBounds p i.castSucc).1 ht.1,
      lt_of_lt_of_le ht.2 (actualPiecewisePartitionBounds p i.succ).2⟩
    unfold g
    have hd := hVD i t ht
    have htan : Tangent (δ t) (V i t) := by
      have hd2 := dotCurveDerivativeActual δ δ t _ _ hd hd
      have he : (fun s=>dot (δ s) (δ s))=ᶠ[nhds t](fun _=>(1:ℝ)) := by
        filter_upwards [Ioo_mem_nhds hti.1 hti.2] with r hr
        exact hδS r ⟨hr.1.le,hr.2.le⟩
      have hh := (hd2.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const t (1:ℝ))
      rw [dotComm (V i t) (δ t)] at hh
      change dot (δ t) (V i t)=0
      linarith
    exact (actualRoundAngleDerivativeBound z (δ t) (V i t) hx
      (hδS t ht') htan ρ hρ0 hρ1).trans (hspeed i t ht)
  have h := (actualPiecewiseGlueIntegrals p f speed hI hbound).2
  change Real.arccos (ρ*dot z (δ 1))-Real.arccos (ρ*dot z (δ 0))≤_ at h
  rw [show dot z (δ 0)=1 from hx,mul_one] at h
  exact h


theorem actualWeakRoundAngleBound
    {x y : Vec (Fin (n+1))} (p : PiecewiseCurve x y)
    (δ : ℝ→Vec (Fin (n+1))) (hδC : ContinuousOn δ (Icc (0:ℝ) 1))
    (hδS : ∀ t∈Icc (0:ℝ) 1,OnSphere (δ t))
    (V : Fin (p.partitionCount+1)→ℝ→Vec (Fin (n+1)))
    (hVC : ∀ i,ContinuousOn (V i) (Icc (p.partition i.castSucc) (p.partition i.succ)))
    (hVD : ∀ i,∀ t∈Ioo (p.partition i.castSucc) (p.partition i.succ),HasDerivAt δ (V i t) t)
    (speed : ℝ→ℝ)
    (hI : ∀ i : Fin (p.partitionCount+1),IntervalIntegrable speed volume (p.partition i.castSucc) (p.partition i.succ))
    (hspeed : ∀ i,∀ t∈Ioo (p.partition i.castSucc) (p.partition i.succ),roundLength (V i t)≤speed t) :
    Real.arccos (dot (δ 0) (δ 1))≤∫ t in (0:ℝ)..1,speed t := by
  let f := fun ρ : ℝ=>Real.arccos (ρ*dot (δ 0) (δ 1))-Real.arccos ρ
  have hc : Continuous f := by
    exact (Real.continuous_arccos.comp (continuous_id.mul continuous_const)).sub Real.continuous_arccos
  have hne : (nhdsWithin (1:ℝ) (Iio 1)).NeBot := nhdsWithin_Iio_neBot le_rfl
  haveI := hne
  have ht : Tendsto f (nhdsWithin (1:ℝ) (Iio 1)) (nhds (f 1)) := hc.continuousAt.continuousWithinAt
  have he : ∀ᶠ ρ in nhdsWithin (1:ℝ) (Iio 1),f ρ≤∫ t in (0:ℝ)..1,speed t := by
    filter_upwards [self_mem_nhdsWithin,(lt_mem_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with ρ hρ hρ'
    exact actualWeakRoundRegularizedAngleBound p δ hδC hδS V hVC hVD speed hI hspeed ρ hρ'.le hρ
  have h := le_of_tendsto ht he
  simpa [f,Real.arccos_one] using h


end
end HomogeneousRanders
