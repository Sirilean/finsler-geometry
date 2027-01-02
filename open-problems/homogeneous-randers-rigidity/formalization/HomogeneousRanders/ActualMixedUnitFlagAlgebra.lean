import HomogeneousRanders.ActualMixedFlagDScalar
import HomogeneousRanders.ActualMixedPhaseZeros

/-! Exact coefficient comparison for the tested unit flag.
All calculations apply to the actual Gram identity and actual
squashed profile, without assuming whole flag curvature. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped ContDiff

theorem actualSinSquaredFourthQuotient (c : ℝ) :
    Tendsto (fun t : ℝ=>(Real.sin (c*t)^2-c^2*t^2)/t^4)
      (nhdsWithin 0 (Ioi 0)) (nhds (-c^4/3)) := by
  let f := fun t : ℝ=>Real.sin (c*t)^2-c^2*t^2
  have hf : ContDiff ℝ ∞ f := by unfold f;fun_prop
  have e1 : deriv f=(fun t=>c*Real.sin (2*c*t)-2*c^2*t) := by
    funext t
    have h := ((((Real.hasDerivAt_sin (c*t)).comp t ((hasDerivAt_id t).const_mul c)).pow 2).sub
      (((hasDerivAt_id t).pow 2).const_mul (c^2))).deriv
    refine h.trans ?_
    rw [show 2*c*t=2*(c*t) by ring,Real.sin_two_mul]
    simp only [id_eq,Function.comp_apply]; ring
  have e2 : deriv (deriv f)=(fun t=>2*c^2*Real.cos (2*c*t)-2*c^2) := by
    rw [e1]
    funext t
    have h := (((Real.hasDerivAt_sin (2*c*t)).comp t ((hasDerivAt_id t).const_mul (2*c))).const_mul c).sub
      ((hasDerivAt_id t).const_mul (2*c^2))
    refine h.deriv.trans ?_
    ring
  have e3 : deriv (deriv (deriv f))=(fun t=> -4*c^3*Real.sin (2*c*t)) := by
    rw [e2]
    funext t
    have h := (((Real.hasDerivAt_cos (2*c*t)).comp t ((hasDerivAt_id t).const_mul (2*c))).const_mul (2*c^2)).sub_const (2*c^2)
    refine h.deriv.trans ?_
    ring
  have e4 : deriv (deriv (deriv (deriv f)))=(fun t=> -8*c^4*Real.cos (2*c*t)) := by
    rw [e3]
    funext t
    have h := ((Real.hasDerivAt_sin (2*c*t)).comp t ((hasDerivAt_id t).const_mul (2*c))).const_mul (-4*c^3)
    refine h.deriv.trans ?_
    ring
  have h := actualFourthJetQuotientLimit f hf.contDiffAt (by simp [f])
    (by rw [e1];simp) (by rw [e2];simp) (by rw [e3];simp)
  rw [e4] at h
  convert h using 1; simp; ring

theorem actualSinFourthQuotient (c : ℝ) :
    Tendsto (fun t : ℝ=>Real.sin (c*t)^4/t^4)
      (nhdsWithin 0 (Ioi 0)) (nhds (c^4)) := by
  let l := nhdsWithin (0:ℝ) (Ioi 0)
  have hd : HasDerivAt (fun t : ℝ=>Real.sin (c*t)) c 0 := by
    simpa using (Real.hasDerivAt_sin (c*0)).comp 0 ((hasDerivAt_id (0:ℝ)).const_mul c)
  have hs : ContDiffAt ℝ ∞ (fun t : ℝ=>Real.sin (c*t)) 0 := by fun_prop
  have hD : Tendsto (deriv (fun t : ℝ=>Real.sin (c*t))) l (nhds c) := by
    have hs' : ContDiffAt ℝ ∞ (deriv (fun t : ℝ=>Real.sin (c*t))) 0 := (hs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
    simpa only [hd.deriv] using (hs'.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  have h := positiveJetQuotientFromDerivative 1 (by norm_num) _ hs (by simp) _ (by simpa using hD)
  have hh := h.pow 4
  simpa [div_pow] using hh



theorem actualMixedNormFourthCoefficient
    (M : ℝ→ℝ) (H c d r2 g K : ℝ)
    (hH : 0<H) (hc : 0<c) (hr : r2<1)
    (hg : H*g=c*(1-r2))
    (hs : ContDiffAt ℝ ∞ M 0)
    (h0 : M 0=0) (h1 : deriv M 0=0)
    (h2 : deriv (deriv M) 0=2*g)
    (h3 : deriv (deriv (deriv M)) 0=0)
    (h4 : deriv (deriv (deriv (deriv M))) 0= -8*K*g)
    (E : ℝ→ℝ)
    (hE : Tendsto (fun t=>E t/t^4) (nhdsWithin 0 (Ioi 0)) (nhds (d*(1-r2)^2*c^4)))
    (hgram : ∀ᶠ t in nhds 0, H*M t=c⁻¹*(1-r2)*Real.sin (c*t)^2+E t) :
    K=c^2*(1-3*c*d*(1-r2)) := by
  let f := fun t : ℝ=>M t-g*t^2
  let q := fun t : ℝ=>g*t^2
  have hq : ContDiffAt ℝ ∞ q 0 := by unfold q;fun_prop
  have q1 : deriv q=(fun t=>2*g*t) := by
    funext t
    have hh := (((hasDerivAt_id t).pow 2).const_mul g).deriv
    refine hh.trans ?_; simp only [id_eq]; ring
  have q2 : deriv (deriv q)=(fun _=>2*g) := by rw [q1];funext t;simpa using ((hasDerivAt_id t).const_mul (2*g)).deriv
  have q3 : deriv (deriv (deriv q))=(fun _=>0) := by rw [q2];funext t;simp
  have q4 : deriv (deriv (deriv (deriv q)))=(fun _=>0) := by rw [q3];funext t;simp
  have hd : ∀ g : ℝ → ℝ, ContDiffAt ℝ ∞ g 0 → ContDiffAt ℝ ∞ (deriv g) 0 := fun g h => (h.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  have e1 := derivSubNearZero M q hs hq
  have e2 := (eventuallyEqDerivNear e1).trans (derivSubNearZero _ _ (hd _ hs) (hd _ hq))
  have e3 := (eventuallyEqDerivNear e2).trans (derivSubNearZero _ _ (hd _ (hd _ hs)) (hd _ (hd _ hq)))
  have e4 := (eventuallyEqDerivNear e3).trans (derivSubNearZero _ _ (hd _ (hd _ (hd _ hs))) (hd _ (hd _ (hd _ hq))))
  have hJ := actualFourthJetQuotientLimit f (hs.sub hq)
    (by simp [f,h0])
    (by rw [show f=(fun t=>M t-q t) from rfl,e1.eq_of_nhds,h1,q1];simp)
    (by rw [show f=(fun t=>M t-q t) from rfl,e2.eq_of_nhds,h2,q2];simp)
    (by rw [show f=(fun t=>M t-q t) from rfl,e3.eq_of_nhds,h3,q3];simp)
  rw [show f=(fun t=>M t-q t) from rfl,e4.eq_of_nhds,h4,q4,sub_zero] at hJ
  have hJ' := hJ.const_mul H
  have hS := (actualSinSquaredFourthQuotient c).const_mul (c⁻¹*(1-r2))
  have hT := hE
  let l := nhdsWithin (0:ℝ) (Ioi 0)
  haveI : NeBot l := by unfold l;rw [←mem_closure_iff_nhdsWithin_neBot,closure_Ioi];exact mem_Ici.mpr le_rfl
  have he : (fun t=>H*((M t-q t)/t^4))=ᶠ[l]
      (fun t=>c⁻¹*(1-r2)*((Real.sin (c*t)^2-c^2*t^2)/t^4)+
        E t/t^4) := by
    filter_upwards [nhdsWithin_le_nhds hgram,self_mem_nhdsWithin] with t ht htpos
    unfold q
    have hc' := hc.ne'
    rw [mul_div_assoc',mul_sub,ht,←mul_assoc H g,hg]
    have hci : c⁻¹ * c = 1 := inv_mul_cancel₀ hc'
    linear_combination ((1-r2)*c*t^2/t^4)*hci
  have hh := tendsto_nhds_unique (hJ'.congr' he) (hS.add hT)
  have hh' : (1-r2)*c*(K-c^2*(1-3*c*d*(1-r2)))=0 := by
    have hc4 : c⁻¹*c^4=c^3 := by field_simp [hc.ne']
    have hh0 : H*(-8*K*g/24)=(1-r2)*(-c^3/3)+d*(1-r2)^2*c^4 := by
      calc
        _=c⁻¹*(1-r2)*(-c^4/3)+d*(1-r2)^2*c^4 := hh
        _=_ := by rw [show c⁻¹*(1-r2)*(-c^4/3)=(c⁻¹*c^4)*(1-r2)*(-1/3) by ring,hc4];ring
    linear_combination -3*hh0 - K*hg
  have hgpos : 0 < g := pos_of_mul_pos_right (show 0 < H*g by rw [hg]; exact mul_pos hc (sub_pos.mpr hr)) hH.le
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh').resolve_left
    (by rw [mul_comm,←hg]; exact (mul_pos hH hgpos).ne'))

/-- Two distinct strictly interior radii already force the same
normalization. No limit at the pure vertical or horizontal edge
and no independent geometric assumption are required. -/
theorem actualSquashedUnitCurvatureParameters (a τ : ℝ) (ha : 0<a)
    (haτ : 0<a+τ)
    (hK : ∀ r : ℝ,0 < r → r < 1 → 
      a^2/(a+τ*r^2)*(1+3*τ*(1-r^2)/(a+τ))=1) :
    a=1 ∧ τ=0 := by
  have hpos : ∀ r : ℝ,0 < r → r < 1 → 0<a+τ*r^2 := by
    intro r hr hr1
    have hr2 : 0≤r^2 := sq_nonneg r
    have hr3 : 0<1-r^2 := by nlinarith
    calc
      0<a*(1-r^2)+(a+τ)*r^2 :=
        add_pos_of_pos_of_nonneg (mul_pos ha hr3) (mul_nonneg haτ.le hr2)
      _=a+τ*r^2 := by ring


  have hclear : ∀ r : ℝ,0 < r → r < 1 → 
      a^2*((a+τ)+3*τ*(1-r^2))=(a+τ*r^2)*(a+τ) := by
    intro r hr hr1
    have hh := hK r hr hr1
    have hden := (hpos r hr hr1).ne'
    calc
      _=(a+τ*r^2)*(a+τ)*(a^2/(a+τ*r^2)*(1+3*τ*(1-r^2)/(a+τ))) := by
        field_simp [hden,haτ.ne']
      _=_ := by rw [hh,mul_one]
  have h1' := hclear (1/2) (by norm_num) (by norm_num)
  have h2' := hclear (1/3) (by norm_num) (by norm_num)
  have hτ : τ*(3*a^2+a+τ)=0 := by linear_combination (-36/5)*h1'+(36/5)*h2'
  have ht : τ=0 := (mul_eq_zero.mp hτ).resolve_right (by nlinarith [sq_nonneg a])
  subst τ
  have h := hK (1/2) (by norm_num) (by norm_num)
  simp [ha.ne',pow_two] at h
  exact ⟨h,rfl⟩

end
end HomogeneousRanders
