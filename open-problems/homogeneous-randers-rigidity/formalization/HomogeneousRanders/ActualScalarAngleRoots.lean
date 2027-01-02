import HomogeneousRanders.ActualScalarAngleFamily
import HomogeneousRanders.RootPersistence
import HomogeneousRanders.MixedSmallTime

/-! The actual angular scalar equation has speed exactly one at
each multiple of pi. Consequently each such level is crossed
at most once at positive time; the first conjugate time is
exactly the unique crossing of pi. No monotonicity of curvature
or of the angle away from its zeros is used. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped Interval
open Filter Topology Set MeasureTheory

theorem scalarAngleAmplitudeRegistered (κ θ : ℝ→ℝ)
    (hκ : Continuous κ) (hθ0 : θ 0=0)
    (hθ : ∀ t,HasDerivAt θ (scalarJacobiAngleField κ t (θ t)) t) :
    let g := fun t=>scalarJacobiAmplitude κ θ t*Real.sin (θ t)
    let gp := fun t=>scalarJacobiAmplitude κ θ t*Real.cos (θ t)
    g 0=0 ∧ gp 0=1 ∧ (∀ t,HasDerivAt g (gp t) t) ∧
      (∀ t,HasDerivAt gp (-κ t*g t) t) := by
  let R := scalarJacobiAmplitude κ θ
  have hθc : Continuous θ := continuous_iff_continuousAt.mpr (fun t=>(hθ t).continuousAt)
  have hR0 : R 0=1 := by simp [R,scalarJacobiAmplitude]
  refine ⟨by simp [scalarJacobiAmplitude,hθ0],by simp [scalarJacobiAmplitude,hθ0],?_,?_⟩
  · intro t
    have hr := scalarJacobiAmplitudeDerivative κ θ hκ hθc t
    have h := hr.mul ((Real.hasDerivAt_sin (θ t)).comp t (hθ t))
    convert h using 1
    unfold scalarJacobiAmplitudeRate scalarJacobiAngleField;dsimp only [Function.comp_apply]
    nlinarith [congrArg (fun z=>scalarJacobiAmplitude κ θ t*Real.cos (θ t)*z) (Real.sin_sq_add_cos_sq (θ t))]
  · intro t
    have hr := scalarJacobiAmplitudeDerivative κ θ hκ hθc t
    have h := hr.mul ((Real.hasDerivAt_cos (θ t)).comp t (hθ t))
    convert h using 1
    unfold scalarJacobiAmplitudeRate scalarJacobiAngleField;dsimp only [Function.comp_apply]
    nlinarith [congrArg (fun z=>scalarJacobiAmplitude κ θ t*κ t*Real.sin (θ t)*z) (Real.sin_sq_add_cos_sq (θ t))]

theorem actualScalarAngleConjugateIff {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hflag : ScalarFlag n F) (hn : 2≤n)
    (γ : ℝ→Vec ι) (hγ : UnitGeodesic n F γ) (θ : ℝ→ℝ)
    (hθ0 : θ 0=0)
    (hθ : ∀ t,HasDerivAt θ (scalarJacobiAngleField
      (actualGlobalScalarGeneral F hflag hn γ hγ) t (θ t)) t)
    (t : ℝ) : ConjugateAt n F γ t ↔ Real.sin (θ t)=0 := by
  let κ := actualGlobalScalarGeneral F hflag hn γ hγ
  have hκ := actualGlobalScalarGeneralSmooth F hflag hn γ hγ
  obtain ⟨f,fp,hf0,hfp0,hf,hfp⟩ := scalarJacobiAngleSolution κ hκ.continuous (Real.pi/2)
  simp at hf0 hfp0
  let g := fun t=>scalarJacobiAmplitude κ θ t*Real.sin (θ t)
  let gp := fun t=>scalarJacobiAmplitude κ θ t*Real.cos (θ t)
  obtain ⟨hg0,hgp0,hg,hgp⟩ := scalarAngleAmplitudeRegistered κ θ hκ.continuous hθ0 hθ
  have hW : ∀ r,f r*gp r-fp r*g r=1 := by
    intro r
    have h := scalarJacobiWronskian κ f g fp gp hf hg hfp hgp r
    change g 0=0 at hg0
    change gp 0=1 at hgp0
    rw [hf0,hfp0,hg0,hgp0] at h
    linarith
  obtain ⟨J,hJ,hJ0⟩ := actualNormalJacobiNonzeroAtAnyTime F hflag.1 hn γ hγ 0
  have h := actualScalarConjugateIff F γ J hγ hJ hflag.1 hJ0 κ f fp g gp hκ
    (actualGlobalScalarNormalOperatorGeneral F hflag hn γ hγ)
    hf0 hfp0 hg0 hgp0 hf hfp hg hgp hW t
  rw [h]
  change scalarJacobiAmplitude κ θ t*Real.sin (θ t)=0 ↔ _
  exact mul_eq_zero.trans (or_iff_right (Real.exp_ne_zero _))

theorem noPositiveToNegativeWithPositiveRoots (f d : ℝ→ℝ)
    (hD : ∀ t,HasDerivAt f (d t) t) (hcont : Continuous d)
    (hroot : ∀ t,0<t → f t=0 → 0<d t)
    (a b : ℝ) (ha : 0<a) (hab : a<b) (hfa : 0<f a) (hfb : f b<0) : False := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun t=>(hD t).continuousAt)
  have hex := intermediate_value_Icc hab.le hf.neg.continuousOn
    (show (0:ℝ)∈Icc (-f a) (-f b) from ⟨by linarith,by linarith⟩)
  obtain ⟨r,hr,hfr⟩ := hex
  let S := {t | t∈Icc a b ∧ f t=0}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_eq hf continuous_const)
  have hnS : S.Nonempty := ⟨r,hr,by linarith⟩
  obtain ⟨c,hc,hmin⟩ := hS.exists_isMinOn hnS continuous_id.continuousOn
  have hac : a<c := lt_of_le_of_ne hc.1.1 (by intro h;rw [←h] at hc;linarith [hc.2])
  have hpos := hroot c (ha.trans hac) hc.2
  have hdc : ∀ᶠ u in nhds c,0<d u := hcont.continuousAt.eventually (lt_mem_nhds hpos)
  obtain ⟨ε,hε,hεmem⟩ := Metric.mem_nhds_iff.mp hdc
  let q := c-min (ε/2) ((c-a)/2)
  have haq : a<q := by unfold q;linarith [min_le_right (ε/2) ((c-a)/2)]
  have hqc : q<c := by unfold q;have hh : 0<min (ε/2) ((c-a)/2) := lt_min (by positivity) (by linarith);linarith
  obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope f hqc hf.continuousOn
    (fun t ht=>(hD t).differentiableAt.differentiableWithinAt)
  have huε : u∈Metric.ball c ε := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    unfold q at hu
    constructor <;> linarith [hu.1,hu.2,min_le_left (ε/2) ((c-a)/2)]
  have hp : 0<d u := hεmem huε
  rw [(hD u).deriv,hc.2] at he
  have hqneg : f q<0 := by
    have hh := (div_pos_iff_of_pos_right (sub_pos.mpr hqc)).mp (he ▸ hp)
    linarith
  obtain ⟨w,hw,hw0⟩ := intermediate_value_Icc haq.le hf.neg.continuousOn
    (show (0:ℝ)∈Icc (-f a) (-f q) from ⟨by linarith,by linarith⟩)
  have hwS : w∈S := ⟨⟨hw.1,hw.2.trans (hqc.le.trans hc.1.2)⟩,by linarith⟩
  have hcw := hmin hwS
  exact (not_le_of_gt (hw.2.trans_lt hqc)) hcw

theorem positiveLevelCrossingUnique (f d : ℝ→ℝ)
    (hD : ∀ t,HasDerivAt f (d t) t) (hcont : Continuous d)
    (hroot : ∀ t,0<t → f t=0 → 0<d t)
    (a b : ℝ) (ha : 0<a) (hb : 0<b) (hfa : f a=0) (hfb : f b=0) : a=b := by
  wlog hab : a≤b generalizing a b
  · exact (this b a hb ha hfb hfa (le_of_not_ge hab)).symm
  by_contra hne
  have hlt := lt_of_le_of_ne hab hne
  let m := (a+b)/2
  have ham : a<m := by unfold m;linarith
  have hmb : m<b := by unfold m;linarith
  obtain ⟨r,s,hr,hra,has,hsm,hfr,hfs⟩ :=
    localRootSignsOfPositiveDerivative f d a m ha ham hfa hD hcont.continuousAt (hroot a ha hfa)
  -- The second left sign can be chosen to lie to the right of m
  -- by applying the same local sign theorem to the translated function.
  let ff := fun t=>f (m+t)
  let dd := fun t=>d (m+t)
  have hh : ∀ t,HasDerivAt ff (dd t) t := by
    intro t
    simpa [ff,dd] using (hD (m+t)).comp t ((hasDerivAt_id t).const_add m)
  obtain ⟨x,y,hx,hxb,hby,hy,hfx,hfy⟩ :=
    localRootSignsOfPositiveDerivative ff dd (b-m) (b-m+1) (by linarith) (by linarith)
      (by unfold ff;rw [show m+(b-m)=b by ring,hfb]) hh
      (hcont.continuousAt.comp ((continuous_const.add continuous_id).continuousAt))
      (by unfold dd;rw [show m+(b-m)=b by ring];exact hroot b hb hfb)
  exact noPositiveToNegativeWithPositiveRoots f d hD hcont hroot s (m+x)
    (ha.trans has) (by linarith) hfs hfx

end
end HomogeneousRanders
