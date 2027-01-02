import HomogeneousRanders.ActualNormalCurvatureChartInvariant

/-! A direct real mean-value proof of the finite jet quotient.
If f(0)=0 and f'(t)/t^(n-1) tends to L from the right, then
f(t)/t^n tends to L/n. Iterating four times yields the actual
fourth coefficient with no appeal to formal power-series jets. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped ContDiff

theorem positiveJetQuotientFromDerivative (n : ℕ) (hn : 0<n)
    (f : ℝ→ℝ) (hfs : ContDiffAt ℝ ∞ f 0) (hf0 : f 0=0) (L : ℝ)
    (hlim : Tendsto (fun t=>deriv f t/t^(n-1)) (nhdsWithin 0 (Ioi 0)) (nhds L)) :
    Tendsto (fun t=>f t/t^n) (nhdsWithin 0 (Ioi 0)) (nhds (L/n)) := by
  let g := fun t : ℝ=>f t-(L/n)*t^n
  have hg0 : g 0=0 := by simp [g,hf0,zero_pow hn.ne']
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hU := (hfs.of_le (m := 1) (by simp)).eventually (by simp)
  rw [Metric.tendsto_nhds] at hlim ⊢
  intro ε hε
  have h1 : ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0),
      dist (deriv f t/t^(n-1)) L<ε := hlim ε hε
  obtain ⟨δ,hδ,hδs⟩ := Metric.mem_nhdsWithin_iff.mp h1
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp hU
  let η := min δ r
  have hη : 0<η := lt_min hδ hr
  have hnear : ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), t∈Metric.ball 0 η :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hη)
  filter_upwards [hnear,self_mem_nhdsWithin] with t ht ht0
  have htP : 0<t := ht0
  have htη : t<η := by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos htP] using ht
  have htδ : t<δ := htη.trans_le (min_le_left _ _)
  have htr : t<r := htη.trans_le (min_le_right _ _)
  have hd : ∀ u∈Icc (0:ℝ) t,DifferentiableAt ℝ f u := by
    intro u hu
    have huU : ContDiffAt ℝ 1 f u := hrU (by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hu.1]
      exact hu.2.trans_lt htr)
    exact huU.differentiableAt le_rfl
  have hD : ∀ u∈Icc (0:ℝ) t,HasDerivAt g (deriv f u-L*u^(n-1)) u := by
    intro u hu
    have he := (hd u hu).hasDerivAt.sub (((hasDerivAt_id u).pow n).const_mul (L/n))
    convert he using 1
    simp only [id_eq]; field_simp [hnR]
  obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope g htP
    (fun u hu=>(hD u hu).continuousAt.continuousWithinAt)
    (fun u hu=>(hD u ⟨hu.1.le,hu.2.le⟩).differentiableAt.differentiableWithinAt)
  have huδ : u∈Metric.ball 0 δ := by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hu.1];exact hu.2.trans htδ
  have hb : dist (deriv f u/u^(n-1)) L < ε := hδs ⟨huδ,hu.1⟩
  rw [Real.dist_eq] at hb
  have hp : 0<u^(n-1) := pow_pos hu.1 _
  have hh : |deriv f u-L*u^(n-1)|<ε*u^(n-1) := by
    have heq : deriv f u/u^(n-1)-L=(deriv f u-L*u^(n-1))/u^(n-1) := by field_simp [hp.ne']
    rw [heq,abs_div,abs_of_pos hp] at hb
    exact (div_lt_iff₀ hp).mp hb
  rw [(hD u ⟨hu.1.le,hu.2.le⟩).deriv,hg0,sub_zero,sub_zero] at he
  have hgEq : g t=(deriv f u-L*u^(n-1))*t := (div_eq_iff htP.ne').mp he.symm
  have huPow : u^(n-1)≤t^(n-1) := pow_le_pow_left₀ hu.1.le hu.2.le _
  have hbound : |g t|<ε*t^n := by
    rw [hgEq,abs_mul,abs_of_pos htP]
    calc
      _ < ε*u^(n-1)*t := mul_lt_mul_of_pos_right hh htP
      _ ≤ ε*t^(n-1)*t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huPow hε.le) htP.le
      _ = _ := by rw [mul_assoc,←pow_succ,show n-1+1=n by omega]
  have heq : f t/t^n-L/n=g t/t^n := by unfold g;field_simp [pow_ne_zero _ htP.ne',hnR]
  rw [Real.dist_eq,heq,abs_div,abs_of_pos (pow_pos htP _)]
  exact (div_lt_iff₀ (pow_pos htP _)).mpr hbound

theorem actualFourthJetQuotientLimit (f : ℝ→ℝ) (hf : ContDiffAt ℝ ∞ f 0)
    (h0 : f 0=0) (h1 : deriv f 0=0) (h2 : deriv (deriv f) 0=0)
    (h3 : deriv (deriv (deriv f)) 0=0) :
    Tendsto (fun t=>f t/t^4) (nhdsWithin 0 (Ioi 0))
      (nhds (deriv (deriv (deriv (deriv f))) 0/24)) := by
  let L := deriv (deriv (deriv (deriv f))) 0
  have hd : ∀ g : ℝ → ℝ, ContDiffAt ℝ ∞ g 0 → ContDiffAt ℝ ∞ (deriv g) 0 :=
    fun g h => (h.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  have hf1 := hd _ hf
  have hf2 := hd _ hf1
  have hf3 := hd _ hf2
  have hf4 := hd _ hf3
  have h4 : Tendsto (deriv (deriv (deriv (deriv f)))) (nhdsWithin 0 (Ioi 0)) (nhds L) :=
    hf4.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ha := positiveJetQuotientFromDerivative 1 (by norm_num) (deriv (deriv (deriv f))) hf3 h3 L
    (by simpa using h4)
  have hb := positiveJetQuotientFromDerivative 2 (by norm_num) (deriv (deriv f)) hf2 h2 (L/1)
    (by simpa using ha)
  have hc := positiveJetQuotientFromDerivative 3 (by norm_num) (deriv f) hf1 h1 ((L/1)/2)
    (by simpa using hb)
  have hd := positiveJetQuotientFromDerivative 4 (by norm_num) f hf h0 (((L/1)/2)/3)
    (by simpa using hc)
  norm_num [L,div_div] at hd ⊢
  exact hd

end
end HomogeneousRanders
