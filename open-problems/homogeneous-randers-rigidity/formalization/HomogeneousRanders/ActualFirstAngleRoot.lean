import HomogeneousRanders.ActualScalarAngleRoots

/-! A genuine first positive conjugate root is the first pi-crossing
of the actual scalar angle. The positive crossing argument also proves
that any positive pi-crossing is the first conjugate root. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set

theorem scalarAnglePositiveAtPositiveTime (κ θ : ℝ→ℝ)
    (hκ : Continuous κ) (hθ0 : θ 0=0)
    (hθ : ∀ t,HasDerivAt θ (scalarJacobiAngleField κ t (θ t)) t)
    (t : ℝ) (ht : 0<t) : 0<θ t := by
  let d := fun r=>scalarJacobiAngleField κ r (θ r)
  have hc : Continuous θ := continuous_iff_continuousAt.mpr (fun r=>(hθ r).continuousAt)
  have hd : Continuous d := by unfold d scalarJacobiAngleField;fun_prop
  have hd0 : d 0=1 := by simp [d,scalarJacobiAngleField,hθ0]
  have hroot : ∀ r,0<r → θ r=0 → 0<d r := by
    intro r hr h
    simp [d,scalarJacobiAngleField,h]
  have hnear : ∀ᶠ r in nhds 0,0<d r := hd.continuousAt.eventually (lt_mem_nhds (by rw [hd0];norm_num))
  obtain ⟨ε,hε,hεmem⟩ := Metric.mem_nhds_iff.mp hnear
  let a := min (ε/2) (t/2)
  have ha : 0<a := lt_min (by positivity) (by positivity)
  have hat : a<t := by unfold a;linarith [min_le_right (ε/2) (t/2)]
  have haε : a<ε := by unfold a;linarith [min_le_left (ε/2) (t/2)]
  have hsmall : ∀ b,0<b → b≤a → 0<θ b := by
    intro b hb hba
    obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope θ hb hc.continuousOn
      (fun r hr=>(hθ r).differentiableAt.differentiableWithinAt)
    have huε : u∈Metric.ball 0 ε := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hu.1]
      exact hu.2.trans_le hba |>.trans haε
    have hdu : 0<d u := hεmem huε
    rw [(hθ u).deriv,hθ0,sub_zero,sub_zero] at he
    exact (div_pos_iff_of_pos_right hb).mp (he ▸ hdu)
  have hpa := hsmall a ha le_rfl
  by_contra ht0
  have ht0' : θ t≤0 := le_of_not_gt ht0
  rcases lt_or_eq_of_le ht0' with hneg|hzero
  · exact noPositiveToNegativeWithPositiveRoots θ d hθ hd hroot a t ha hat hpa hneg
  · have hdc : ∀ᶠ r in nhds t,0<d r := hd.continuousAt.eventually (lt_mem_nhds (hroot t ht hzero))
    obtain ⟨δ,hδ,hδmem⟩ := Metric.mem_nhds_iff.mp hdc
    let b := t-min (δ/2) ((t-a)/2)
    have hab : a<b := by unfold b;linarith [min_le_right (δ/2) ((t-a)/2)]
    have hbt : b<t := by unfold b;have h : 0<min (δ/2) ((t-a)/2) := lt_min (by positivity) (by linarith);linarith
    obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope θ hbt hc.continuousOn
      (fun r hr=>(hθ r).differentiableAt.differentiableWithinAt)
    have huδ : u∈Metric.ball t δ := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      unfold b at hu
      constructor <;> linarith [hu.1,hu.2,min_le_left (δ/2) ((t-a)/2)]
    have hp : 0<d u := hδmem huδ
    rw [(hθ u).deriv,hzero] at he
    have hbneg : θ b<0 := by
      change 0<scalarJacobiAngleField κ u (θ u) at hp
      have hh := (div_pos_iff_of_pos_right (sub_pos.mpr hbt)).mp (he ▸ hp)
      linarith
    exact noPositiveToNegativeWithPositiveRoots θ d hθ hd hroot a b ha hab hpa hbneg

theorem scalarAnglePiUnique (κ θ : ℝ→ℝ) (hκ : Continuous κ)
    (hθ : ∀ t,HasDerivAt θ (scalarJacobiAngleField κ t (θ t)) t)
    (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (hA : θ a=Real.pi) (hB : θ b=Real.pi) : a=b := by
  let f := fun t=>θ t-Real.pi
  let d := fun t=>scalarJacobiAngleField κ t (θ t)
  have hc : Continuous θ := continuous_iff_continuousAt.mpr (fun t=>(hθ t).continuousAt)
  have hd : Continuous d := by unfold d scalarJacobiAngleField;fun_prop
  have hD : ∀ t,HasDerivAt f (d t) t := fun t=>(hθ t).sub_const _
  have hroot : ∀ t,0<t → f t=0 → 0<d t := by
    intro t ht h
    have he : θ t=Real.pi := sub_eq_zero.mp h
    simp [d,scalarJacobiAngleField,he]
  exact positiveLevelCrossingUnique f d hD hd hroot a b ha hb (by simp [f,hA]) (by simp [f,hB])

theorem actualFirstConjugateAnglePi {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hflag : ScalarFlag n F) (hn : 2≤n)
    (γ : ℝ→Vec ι) (hγ : UnitGeodesic n F γ) (θ : ℝ→ℝ)
    (hθ0 : θ 0=0)
    (hθ : ∀ t,HasDerivAt θ (scalarJacobiAngleField
      (actualGlobalScalarGeneral F hflag hn γ hγ) t (θ t)) t) (T : ℝ) :
    FirstConjugateAt n F γ T ↔ 0<T ∧ θ T=Real.pi := by
  let κ := actualGlobalScalarGeneral F hflag hn γ hγ
  have hκ := (actualGlobalScalarGeneralSmooth F hflag hn γ hγ).continuous
  have hc : Continuous θ := continuous_iff_continuousAt.mpr (fun t=>(hθ t).continuousAt)
  have hpos := scalarAnglePositiveAtPositiveTime κ θ hκ hθ0 hθ
  have hroot := actualScalarAngleConjugateIff F hflag hn γ hγ θ hθ0 hθ
  have hgt : ∀ t,0<t → Real.sin (θ t)=0 → Real.pi≤θ t := by
    intro t ht hz
    by_contra h
    exact (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (hpos t ht) (lt_of_not_ge h))) hz
  have hcross : ∀ t,0<t → Real.pi≤θ t → ∃ r,0<r ∧ r≤t ∧ θ r=Real.pi := by
    intro t ht h
    obtain ⟨r,hr,he⟩ := intermediate_value_Icc ht.le hc.continuousOn
      (show Real.pi∈Icc (θ 0) (θ t) from ⟨by rw [hθ0];exact Real.pi_pos.le,h⟩)
    have hr0 : 0<r := lt_of_le_of_ne hr.1 (by intro h;rw [←h,hθ0] at he;exact Real.pi_ne_zero he.symm)
    exact ⟨r,hr0,hr.2,he⟩
  constructor
  · intro h
    have hπ := hgt T h.1 ((hroot T).mp h.2.1)
    obtain ⟨r,hr,hrT,he⟩ := hcross T h.1 hπ
    have hrC : ConjugateAt n F γ r := (hroot r).mpr (by rw [he,Real.sin_pi])
    have hrEq : r=T := eq_of_le_of_not_lt hrT (fun hlt=>h.2.2 r hr hlt hrC)
    exact ⟨h.1,hrEq ▸ he⟩
  · rintro ⟨hT,hπ⟩
    refine ⟨hT,(hroot T).mpr (by rw [hπ,Real.sin_pi]),?_⟩
    intro t ht htT hC
    obtain ⟨r,hr,hrt,he⟩ := hcross t ht (hgt t ht ((hroot t).mp hC))
    have heq := scalarAnglePiUnique κ θ hκ hθ r T hr hT he hπ
    exact (not_lt_of_ge (heq ▸ hrt)) htT

end
end HomogeneousRanders
