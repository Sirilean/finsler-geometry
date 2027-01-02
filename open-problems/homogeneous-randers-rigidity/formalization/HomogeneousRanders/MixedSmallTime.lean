import HomogeneousRanders.DualVelocityMomentumUnique

/-!
# Actual mixed state persists for small time

The geodesic's co-direction is its actual normalized momentum and
is continuous. The interior mixed condition therefore persists.
The horizontal moment has a strictly positive real first
derivative at zero, so b(t) is nonzero for small positive t.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped BigOperators

theorem eventuallyPositiveToRight (f d : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (d t) t) (hzero : f 0=0)
    (hd : ContinuousAt d 0) (hpos : 0<d 0) :
    ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), 0<f t := by
  have hnear : ∀ᶠ t in nhds (0:ℝ), 0<d t := hd.eventually (lt_mem_nhds hpos)
  obtain ⟨ε,hε,hεmem⟩ := Metric.mem_nhds_iff.mp hnear
  have hsmall : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), t∈Metric.ball 0 ε :=
    (nhdsWithin_le_nhds : nhdsWithin (0:ℝ) (Set.Ioi 0)≤nhds 0)
      (Metric.ball_mem_nhds 0 hε)
  filter_upwards [hsmall,self_mem_nhdsWithin] with t ht ht0
  have ht' : 0<t := ht0
  have htε : t<ε := by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos ht'] using ht
  have hc : ContinuousOn f (Set.Icc 0 t) :=
    fun s hs => (hf s).continuousAt.continuousWithinAt
  have hs : DifferentiableOn ℝ f (Set.Ioo 0 t) :=
    fun s hs => (hf s).differentiableAt.differentiableWithinAt
  obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope f ht' hc hs
  have hball : u∈Metric.ball 0 ε := by
    simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hu.1] using hu.2.trans htε
  have hdu := hεmem hball
  rw [(hf u).deriv,hzero,sub_zero,sub_zero] at he
  have h := (div_pos_iff_of_pos_right ht').mp (by rw [←he]; exact hdu)
  exact h

theorem momentCoordinatesContinuous {k : ℕ}
    (x p : ℝ → Vec (QIndex k)) (hx : Continuous x) (hp : Continuous p) :
    Continuous (fun t => momentCoordinates (x t) (p t)) := by
  apply continuous_pi
  intro i
  fin_cases i <;>
    simp [momentCoordinates,imagCoordinates,qHerm,qSum,Q4.mul,Q4.conj,fromReal] <;> fun_prop

theorem actualMixedStateSmallTime {k : ℕ}
    (F : SphereMetric (QIndex k)) (n : ℕ) (γ : ℝ → Vec (QIndex k))
    (hγ : UnitGeodesic n F γ)
    (x p y : Vec (QIndex k)) (hx : OnSphere x)
    (hp : Tangent x p) (hpp : dot p p=1) (hy : DualVelocity F x p y)
    (hγ0 : γ 0=x) (hγd : deriv γ 0=y)
    (hv : dot (momentCoordinates x p) (momentCoordinates x p)<1) :
    let pcurve := fun t => roundUnitMomentum F (γ t) (deriv γ t)
    let vcurve := fun t => momentCoordinates (γ t) (pcurve t)
    Continuous vcurve ∧ vcurve 0=momentCoordinates x p ∧
      ∀ᶠ t in nhds (0:ℝ), dot (vcurve t) (vcurve t)<1 := by
  let pcurve := fun t => roundUnitMomentum F (γ t) (deriv γ t)
  let vcurve := fun t => momentCoordinates (γ t) (pcurve t)
  have hpc : Continuous pcurve := (actualMomentumAlongUnitGeodesic F n γ hγ).continuous
  have hvc := momentCoordinatesContinuous γ pcurve hγ.1.continuous hpc
  have hp0 : pcurve 0=p := by unfold pcurve; rw [hγ0,hγd,actualRoundMomentumOfDualVelocity F x p y hx hp hpp hy]
  have hv0 : vcurve 0=momentCoordinates x p := by unfold vcurve; rw [hγ0,hp0]
  have hcont : ContinuousAt (fun t => dot (vcurve t) (vcurve t)) 0 :=
    selfDotContinuous.continuousAt.comp hvc.continuousAt
  exact ⟨hvc,hv0,hcont.eventually (gt_mem_nhds (by change dot (vcurve 0) (vcurve 0)<1; rwa [hv0]))⟩

theorem actualHorizontalMomentNonzeroSmallTime {k : ℕ}
    (F : SphereMetric (QIndex k)) (n : ℕ) (γ : ℝ → Vec (QIndex k))
    (hγ : UnitGeodesic n F γ) (e x y : Vec (QIndex k)) (a : ℝ)
    (ha : 0<a) (h0 : γ 0=x) (hd0 : deriv γ 0=y)
    (hex : qHerm (fromReal e) (fromReal x)=Q4.zero)
    (hey : qHerm (fromReal e) (fromReal y)=Q4.realQ a) :
    ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0),
      Q4.sqNorm (qHerm (fromReal e) (fromReal (γ t)))≠0 := by
  let f := fun t => dot e (γ t)
  let d := fun t => dot e (deriv γ t)
  have hder : ∀ t, HasDerivAt f (d t) t := by
    intro t
    have hγt := (hγ.1.differentiable (by simp) t).hasDerivAt
    have h := (dotCLM e).hasFDerivAt.comp_hasDerivAt t hγt
    simpa [Function.comp_def,f,d,dotCLM_apply,dotSwapActual] using h
  have hf0 : f 0=0 := by
    unfold f
    rw [h0,←qHermRealPart,hex]
    rfl
  have hd0' : d 0=a := by
    unfold d
    rw [hd0,←qHermRealPart,hey]
    simp [Q4.realQ,Q4.scale,Q4.one]
  have hdc : ContinuousAt d 0 :=
    (fixedDotContinuous e).continuousAt.comp (((contDiff_infty_iff_deriv.mp hγ.1).2).continuous.continuousAt)
  have hpositive := eventuallyPositiveToRight f d hder hf0 hdc (by rwa [hd0'])
  filter_upwards [hpositive] with t ht
  intro hzero
  have hq := qSquareNormZero _ hzero
  have hreal := congrArg Q4.r hq
  rw [qHermRealPart] at hreal
  exact (ne_of_gt ht) hreal

end
end HomogeneousRanders
