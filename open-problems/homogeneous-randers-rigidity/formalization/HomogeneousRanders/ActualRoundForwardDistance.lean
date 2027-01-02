import HomogeneousRanders.ActualRoundDistanceAngle

/-! Actual round path distance equals the principal angle.
The lower bound holds for the exact original PiecewiseCurve
definition (all partitions), by regularized angle FTC. A
single smooth constant-speed great-circle arc realizes it. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Set Filter Topology MeasureTheory
variable {n : ℕ}

theorem actualRoundRegularizedLengthBound (x y : Vec (Fin (n+1)))
    (p : PiecewiseCurve x y) (hx : OnSphere x) (ρ : ℝ) (hρ0 : 0≤ρ) (hρ1 : ρ<1) :
    Real.arccos (ρ*dot x y)-Real.arccos ρ≤curveLength (actualRoundSphereMetric (n+1)) p := by
  let f := fun t=>Real.arccos (ρ*dot x (p.γ t))
  let speed := fun t=>roundLength (deriv p.γ t)
  have hI (i : Fin (p.partitionCount+1)) : IntervalIntegrable speed volume
      (p.partition i.castSucc) (p.partition i.succ) := by
    apply actualPiecewiseAdjacentPhaseIntegrable p i (fun z=>roundLength z.2)
    unfold roundLength dot
    fun_prop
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
      have h := (dotCLM x).continuous.comp_continuousOn ((p.differentiablePieces i).continuousOn)
      simpa [dotCLM_apply,dotComm] using continuousOn_const.mul h
    obtain ⟨w,hw,he⟩ := actualPiecewiseAdjacentDerivativeRepresentative p i
    let g := fun t=> -(1/Real.sqrt (1-(ρ*dot x (p.γ t))^2))*(ρ*dot x (w t))
    have hD (t : ℝ) (ht : t∈Icc a b) : 0<1-(ρ*dot x (p.γ t))^2 := by
      have h := actualRoundUnitDotBounds x (p.γ t) hx (p.staysOnSphere t (hsub ht))
      have h' : -1<ρ*dot x (p.γ t) ∧ ρ*dot x (p.γ t)<1 := by
        constructor
        · have hh := mul_le_mul_of_nonneg_left h.1 hρ0;linarith
        · have hh := mul_le_mul_of_nonneg_left h.2 hρ0;linarith
      nlinarith [mul_pos (sub_pos.mpr h'.2) (by linarith [h'.1] : 0<1+ρ*dot x (p.γ t))]
    have hγ := (p.differentiablePieces i).continuousOn
    have hdot : ContinuousOn (fun t=>dot x (p.γ t)) (Icc a b) := by
      have hh := (dotCLM x).continuous.comp_continuousOn hγ
      simpa [Function.comp_def,dotCLM_apply,dotComm] using hh
    have hdotw : ContinuousOn (fun t=>dot x (w t)) (Icc a b) := by
      have hh := (dotCLM x).continuous.comp_continuousOn hw
      simpa [Function.comp_def,dotCLM_apply,dotComm] using hh
    have hden : ContinuousOn (fun t=>Real.sqrt (1-(ρ*dot x (p.γ t))^2)) (Icc a b) :=
      Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub ((continuousOn_const.mul hdot).pow 2))
    have hg : ContinuousOn g (Icc a b) :=
      ((continuousOn_const.div hden (fun t ht=>ne_of_gt (Real.sqrt_pos.2 (hD t ht)))).neg).mul
        (continuousOn_const.mul hdotw)
    have hgi : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab.le
    have hder (t : ℝ) (ht : t∈Ioo a b) : HasDerivAt f (g t) t := by
      unfold g f
      rw [he t ht]
      exact actualRoundRegularizedAngleDeriv x p.γ t (actualPiecewiseInteriorDifferentiable p i t ht)
        hx (p.staysOnSphere t (hsub (Ioo_subset_Icc_self ht))) ρ hρ0 hρ1
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hcont hder hgi
    rw [←hFTC]
    apply intervalIntegral.integral_mono_on_of_le_Ioo hab.le hgi (hI i)
    intro t ht
    have ht' := hsub (Ioo_subset_Icc_self ht)
    have hti : t∈Ioo (0:ℝ) 1 := ⟨lt_of_le_of_lt (actualPiecewisePartitionBounds p i.castSucc).1 ht.1,
      lt_of_lt_of_le ht.2 (actualPiecewisePartitionBounds p i.succ).2⟩
    unfold g speed
    rw [he t ht]
    exact actualRoundAngleDerivativeBound x (p.γ t) (deriv p.γ t) hx
      (p.staysOnSphere t ht') (actualPiecewiseCurveInteriorTangent p t hti) ρ hρ0 hρ1
  have h := (actualPiecewiseGlueIntegrals p f speed hI hbound).2
  change Real.arccos (ρ*dot x (p.γ 1))-Real.arccos (ρ*dot x (p.γ 0))≤_ at h
  rw [p.start,p.finish,show dot x x=1 from hx,mul_one] at h
  exact h

theorem actualRoundCurveLengthLower (x y : Vec (Fin (n+1)))
    (p : PiecewiseCurve x y) (hx : OnSphere x) :
    Real.arccos (dot x y)≤curveLength (actualRoundSphereMetric (n+1)) p := by
  let f := fun ρ : ℝ=>Real.arccos (ρ*dot x y)-Real.arccos ρ
  have hc : Continuous f := by
    exact (Real.continuous_arccos.comp (continuous_id.mul continuous_const)).sub Real.continuous_arccos
  have hne : (nhdsWithin (1:ℝ) (Iio 1)).NeBot := nhdsWithin_Iio_neBot le_rfl
  haveI := hne
  have ht : Tendsto f (nhdsWithin (1:ℝ) (Iio 1)) (nhds (f 1)) := hc.continuousAt.continuousWithinAt
  have he : ∀ᶠ ρ in nhdsWithin (1:ℝ) (Iio 1),f ρ≤curveLength (actualRoundSphereMetric (n+1)) p := by
    filter_upwards [self_mem_nhdsWithin,(lt_mem_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with ρ hρ hρ'
    exact actualRoundRegularizedLengthBound x y p hx ρ hρ'.le hρ
  have h := le_of_tendsto ht he
  simpa [f,Real.arccos_one] using h

theorem actualRoundCurveRealizesAngle (hn : 1≤n) (x y : Vec (Fin (n+1)))
    (hx : OnSphere x) (hy : OnSphere y) :
    ∃ p : PiecewiseCurve x y,curveLength (actualRoundSphereMetric (n+1)) p=Real.arccos (dot x y) := by
  obtain ⟨t,u,hut,hu,hyu,hcos⟩ := actualRoundUnitPairPolar hn x y hx hy
  -- Choose the principal angle, whose sine is nonnegative. The
  -- construction of the preceding polar lemma uses this exact t.
  let a := dot x y
  let T := Real.arccos a
  let w := y-a • x
  have hw : Tangent x w := by
    change dot x (y-a • x)=0
    rw [dotSubRight,dotSmulRight,show dot x x=1 from hx,mul_one];exact sub_self _
  have hww : dot w w=1-a^2 := by
    unfold w
    rw [dotSubLeft,dotSubRight,dotSubRight,dotSmulRight,dotSmulLeft,
      dotSmulLeft,dotSmulRight,show dot x x=1 from hx,show dot y y=1 from hy,dotComm y x]
    dsimp [a];ring
  have ha := actualRoundUnitDotBounds x y hx hy
  have hcosT : Real.cos T=a := Real.cos_arccos ha.1 ha.2
  have hsinT : Real.sin T=roundLength w := by rw [Real.sin_arccos];unfold roundLength;rw [hww]
  let v := if h : w=0 then u else (roundLength w)⁻¹ • w
  have hvt : Tangent x v := by
    by_cases h : w=0
    · simpa [v,h] using hut
    · simpa [v,h] using tangentScaled x w ((roundLength w)⁻¹) hw
  have hv1 : dot v v=1 := by
    by_cases h : w=0
    · simpa [v,h] using hu
    · simpa [v,h] using normalizedRoundDirection w h
  have hyT : Real.cos T • x+Real.sin T • v=y := by
    rw [hcosT,hsinT]
    by_cases h : w=0
    · rw [h,show roundLength (0:Vec (Fin (n+1)))=0 by simp [roundLength,dot],zero_smul,add_zero]
      exact (sub_eq_zero.mp h).symm
    · rw [show v=(roundLength w)⁻¹ • w by simp [v,h],smul_smul,
        mul_inv_cancel₀ (ne_of_gt (roundLengthPositive w h)),one_smul]
      unfold w;abel
  let γ := fun s : ℝ=>Real.cos (T*s) • x+Real.sin (T*s) • v
  have hγS (s : ℝ) : OnSphere (γ s) := by
    unfold OnSphere γ
    rw [dotAddLeft,dotAddRight,dotAddRight,dotSmulLeft,dotSmulRight,dotSmulLeft,dotSmulRight,
      dotSmulLeft,dotSmulRight,dotSmulLeft,dotSmulRight,show dot x x=1 from hx,
      show dot x v=0 from hvt,dotComm v x,show dot x v=0 from hvt,hv1]
    nlinarith [Real.cos_sq_add_sin_sq (T*s)]
  have hγsmooth : ContDiff ℝ ∞ γ := by unfold γ;fun_prop
  let p : PiecewiseCurve x y :=
    { γ:=γ,start:=by simp [γ],finish:=by simpa [γ] using hyT,
      staysOnSphere:=fun s _=>hγS s,continuous:=hγsmooth.continuous.continuousOn,
      partitionCount:=0,partition:=fun i : Fin 2=>i.val,
      partitionStart:=by norm_num,partitionEnd:=by norm_num,
      partitionStrict:=by intro i j h;exact Nat.cast_lt.mpr (show i.val < j.val from h),
      differentiablePieces:=fun i=>(hγsmooth.of_le (by simp : (1:WithTop ℕ∞)≤∞)).contDiffOn }
  refine ⟨p,?_⟩
  have hlen (s : ℝ) : roundLength (deriv γ s)=T := by
    have hT : 0≤T := Real.arccos_nonneg _
    have hd := (hasDerivAt_id s).const_mul T
    have hcos := (Real.hasDerivAt_cos (T*s)).comp s hd
    have hsin := (Real.hasDerivAt_sin (T*s)).comp s hd
    have hh := (hcos.smul_const x).add (hsin.smul_const v)
    have he : deriv γ s=T • ((-Real.sin (T*s)) • x+Real.cos (T*s) • v) := by
      refine hh.deriv.trans ?_
      rw [smul_add,smul_smul,smul_smul]
      congr 2 <;> ring
    rw [he,actualRoundLengthPositiveScale _ T hT]
    have hnorm : roundLength ((-Real.sin (T*s)) • x+Real.cos (T*s) • v)=1 := by
      unfold roundLength
      rw [dotAddLeft,dotAddRight,dotAddRight,dotSmulLeft,dotSmulRight,dotSmulLeft,dotSmulRight,
        dotSmulLeft,dotSmulRight,dotSmulLeft,dotSmulRight,show dot x x=1 from hx,
        show dot x v=0 from hvt,dotComm v x,show dot x v=0 from hvt,hv1]
      have hh : (-Real.sin (T*s))*(-Real.sin (T*s)*1)+(-Real.sin (T*s))*(Real.cos (T*s)*0)+
          (Real.cos (T*s)*(-Real.sin (T*s)*0)+Real.cos (T*s)*(Real.cos (T*s)*1))=1 := by
        nlinarith [Real.cos_sq_add_sin_sq (T*s)]
      rw [hh,Real.sqrt_one]
    rw [hnorm,mul_one]
  change (∫ s in (0:ℝ)..1,roundLength (deriv γ s))=T
  rw [show (fun s=>roundLength (deriv γ s))=(fun _=>T) from funext hlen]
  simp

theorem actualRoundForwardDistance (hn : 1≤n) (x y : Vec (Fin (n+1)))
    (hx : OnSphere x) (hy : OnSphere y) :
    forwardDistance (actualRoundSphereMetric (n+1)) x y=Real.arccos (dot x y) := by
  obtain ⟨p,hp⟩ := actualRoundCurveRealizesAngle hn x y hx hy
  unfold forwardDistance
  have hmin : ∀ a∈{s : ℝ | ∃ p : PiecewiseCurve x y,s=curveLength (actualRoundSphereMetric (n+1)) p},
      Real.arccos (dot x y)≤a := by
    rintro a ⟨q,rfl⟩
    exact actualRoundCurveLengthLower x y q hx
  apply le_antisymm
  · exact csInf_le ⟨_,hmin⟩ ⟨p,hp.symm⟩
  · exact le_csInf ⟨_,⟨p,hp.symm⟩⟩ hmin

end
end HomogeneousRanders
