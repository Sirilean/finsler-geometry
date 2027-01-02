import HomogeneousRanders.RadialSpherePath

/-!
# Actual radial support profile from scalar D

Use the established radial gradient along explicit normalized
segments. All equal-radius points of the three-dimensional open
ball have equal profile after subtracting the actual center linear
term. The radial profile is defined by a coordinate-axis restriction
and its derivative vanishes at zero.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators

theorem localBasisUnit (i : Fin 3) : dot (localBasis i) (localBasis i)=1 := by
  classical
  simp [dot,localBasis,mul_ite]

theorem localBasisOrthogonal (i j : Fin 3) (h : i≠j) :
    dot (localBasis i) (localBasis j)=0 := by
  classical
  simp [dot,localBasis,mul_ite,h.symm]

theorem radialGradientAlongArc {k : ℕ} (hk : 2≤k)
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (hscalar : ∀ v : Vec (Fin 3), dot v v<1 →
      ∃ d : ℝ, mixedD hk F v=d • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (a b : Vec (Fin 3)) (r : ℝ) (hr : 0<r) (hr1 : r<1)
    (ha : roundLength a=r) (hb : roundLength b=r) (hanti : b≠-a) :
    phiFromSupport hk F b-dot b (phiGrad hk F 0)=
      phiFromSupport hk F a-dot a (phiGrad hk F 0) := by
  let Φ := phiFromSupport hk F
  let g := phiGrad hk F
  let w := g 0
  let γ := normalizedArc a b r
  have han : a≠0 := by intro h; rw [h] at ha; simp [roundLength,dot] at ha; linarith
  have hAA : dot a a=r^2 := by
    have h := Real.sq_sqrt (roundDotSelfNonneg a)
    change (roundLength a)^2=dot a a at h
    rw [ha] at h
    exact h.symm
  have hBB : dot b b=r^2 := by
    have h := Real.sq_sqrt (roundDotSelfNonneg b)
    change (roundLength b)^2=dot b b at h
    rw [hb] at h
    exact h.symm
  have hseg : ∀ t∈Set.Icc (0:ℝ) 1, a+t • (b-a)≠0 :=
    fun t ht => nonAntipodalSegmentNonzero a b (hAA.trans hBB.symm) han hanti t ht
  have hγn : ∀ t∈Set.Icc (0:ℝ) 1, dot (γ t) (γ t)=r^2 :=
    fun t ht => normalizedArcNorm a b r t (hseg t ht)
  have hinside : ∀ t∈Set.Icc (0:ℝ) 1, dot (γ t) (γ t)<1 := by
    intro t ht
    rw [hγn t ht]
    nlinarith [mul_pos hr (sub_pos.mpr hr1)]
  have hnon : ∀ t∈Set.Icc (0:ℝ) 1, γ t≠0 := by
    intro t ht hzero
    have h := hγn t ht
    rw [hzero] at h
    simp [dot] at h
    nlinarith
  have hd : ∀ t∈Set.Icc (0:ℝ) 1, DifferentiableAt ℝ γ t :=
    fun t ht => normalizedArcDifferentiable a b r t (hseg t ht)
  have horth : ∀ t∈Set.Icc (0:ℝ) 1, dot (γ t) (deriv γ t)=0 :=
    fun t ht => normalizedArcOrthogonal a b r t (hseg t ht)
  have hgrad : ∀ t∈Set.Icc (0:ℝ) 1, HasFDerivAt Φ (dotCLM (g (γ t))) (γ t) := by
    intro t ht
    have hs := mixedProfileDifferentiableAt hk F (γ t) (hinside t ht)
    convert hs.hasFDerivAt using 1
    ext u
    rw [dotCLM_apply]
    exact (phiGradientPairing hk F _ _).symm
  have hrad : ∀ t∈Set.Icc (0:ℝ) 1, ∃ d : ℝ, g (γ t)-w=d • γ t :=
    fun t ht => actualRadialPhiGradient hk F hF hscalar (γ t) (hinside t ht) (hnon t ht)
  have he := radialGradientConstantAlongSphere Φ g γ w r hd horth hgrad hrad
  obtain ⟨h0,h1⟩ := normalizedArcEndpoints a b r hr ha hb
  change γ 0=a at h0
  change γ 1=b at h1
  rwa [h0,h1] at he

/-- Connect antipodal points through one of two explicit basis
directions which cannot both lie on the same line. -/
theorem actualRadialProfileEqualRadius {k : ℕ} (hk : 2≤k)
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (hscalar : ∀ v : Vec (Fin 3), dot v v<1 →
      ∃ d : ℝ, mixedD hk F v=d • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (a b : Vec (Fin 3)) (r : ℝ) (hr : 0<r) (hr1 : r<1)
    (ha : roundLength a=r) (hb : roundLength b=r) :
    phiFromSupport hk F b-dot b (phiGrad hk F 0)=
      phiFromSupport hk F a-dot a (phiGrad hk F 0) := by
  by_cases hanti : b=-a
  · let u := r • localBasis (0:Fin 3)
    let w := r • localBasis (1:Fin 3)
    have huR : roundLength u=r := by
      unfold u roundLength
      rw [dotSmulLeft,dotSmulRight,localBasisUnit,mul_one,←sq,Real.sqrt_sq_eq_abs,abs_of_pos hr]
    have hwR : roundLength w=r := by
      unfold w roundLength
      rw [dotSmulLeft,dotSmulRight,localBasisUnit,mul_one,←sq,Real.sqrt_sq_eq_abs,abs_of_pos hr]
    have huw : dot u w=0 := by
      unfold u w
      rw [dotSmulLeft,dotSmulRight,localBasisOrthogonal _ _ (by decide),mul_zero,mul_zero]
    have hww : dot w w=r^2 := by
      unfold w
      rw [dotSmulLeft,dotSmulRight,localBasisUnit,mul_one]
      ring
    have huu : dot u u=r^2 := by
      unfold u
      rw [dotSmulLeft,dotSmulRight,localBasisUnit,mul_one]
      ring
    have hc : ∃ z : Vec (Fin 3), roundLength z=r ∧ z≠a ∧ z≠-a := by
      by_cases hu1 : u=a
      · refine ⟨w,hwR,?_,?_⟩
        · intro hw1
          rw [hu1,←hw1,hww] at huw
          nlinarith
        · intro hw1
          have hu' : u=-w := by rw [hw1,neg_neg,hu1]
          rw [hu'] at huw
          have hneg : dot (-w) w= -dot w w := by simp [dot,Finset.sum_neg_distrib]
          rw [hneg,hww] at huw
          nlinarith
      · by_cases hu2 : u=-a
        · refine ⟨w,hwR,?_,?_⟩
          · intro hw1
            rw [hu2,←hw1] at huw
            have hneg : dot (-w) w= -dot w w := by simp [dot,Finset.sum_neg_distrib]
            rw [hneg,hww] at huw
            nlinarith
          · intro hw1
            rw [hu2,←hw1,hww] at huw
            nlinarith
        · exact ⟨u,huR,hu1,hu2⟩
    obtain ⟨z,hz,hza,hzanti⟩ := hc
    have h1 := radialGradientAlongArc hk F hF hscalar a z r hr hr1 ha hz hzanti
    have h2 := radialGradientAlongArc hk F hF hscalar z b r hr hr1 hz hb
      (by intro h; rw [hanti] at h; exact hza (neg_injective h.symm))
    exact h2.trans h1
  · exact radialGradientAlongArc hk F hF hscalar a b r hr hr1 ha hb hanti

/-- Direct original RadialSupportGoal: the output profile is the
actual restriction to one fixed radius, not an arbitrary function. -/
theorem actualRadialSupport : RadialSupportGoal := by
  intro k hk F hF hscalar
  let Φ := phiFromSupport hk F
  let w := phiGrad hk F 0
  let e := localBasis (0:Fin 3)
  let ψ := fun r : ℝ => Φ (r • e)-dot (r • e) w
  have hφ := mixedProfileDifferentiableAt hk F (0 : Vec (Fin 3)) (by simp [dot])
  have hline : HasDerivAt (fun t : ℝ => t • e) e 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const e
  have h1 := (show HasFDerivAt (phiFromSupport hk F) (fderiv ℝ (phiFromSupport hk F) 0) ((0:ℝ) • e) by simpa using hφ.hasFDerivAt).comp_hasDerivAt (0:ℝ) hline
  have h2 := (dotCLM w).hasFDerivAt.comp_hasDerivAt (0:ℝ) hline
  have hψ : HasDerivAt ψ 0 0 := by
    have hd := h1.sub h2
    simpa only [ψ,Φ,Pi.sub_def,Function.comp_def,dotCLM_apply,phiGradientPairing,w,sub_self] using hd
  refine ⟨ψ,w,hψ.deriv,?_⟩
  intro v hv
  by_cases hvn : v=0
  · subst v
    simp [ψ,Φ,w,roundLength,dot]
  · let r := roundLength v
    have hr : 0<r := roundLengthPositive v hvn
    have hsq : r^2=dot v v := Real.sq_sqrt (roundDotSelfNonneg v)
    have hr1 : r<1 := by
      by_contra! he
      nlinarith
    have heR : roundLength (r • e)=r := by
      unfold roundLength e
      rw [dotSmulLeft,dotSmulRight,localBasisUnit,mul_one,←sq,Real.sqrt_sq_eq_abs,abs_of_pos hr]
    have he := actualRadialProfileEqualRadius hk F hF hscalar (r • e) v r hr hr1 heR rfl
    change Φ v-dot v w=ψ r at he
    rw [dotSwapActual]
    exact by linarith

end
end HomogeneousRanders
