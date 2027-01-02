import HomogeneousRanders.ActualComplexJacobi

namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped ContDiff

theorem actual_complex_normalized_speed_one {l d:ℕ} (hl:2≤l) (hd:2≤d)
    (special:Bool) (hls:special=true→3≤l) (F:SphereMetric (CIndex l)) (hF:ComplexStandardInvariant special F)
    (hflag:ScalarFlag d F) (hFirst:∀ γ,UnitGeodesic d F γ→FirstConjugateAt d F γ Real.pi)
    (s:ℝ) (hs:|s|<1):complexProfileC hl F s=1:=by
  let c:=complexProfileC hl F s
  obtain ⟨γ,J,hγ,hJ,hJ0,hJd,hc,hzero,hnon⟩:=actual_complex_jacobi_first_zero hl special hls F hF hflag s hs
  have hπ: J Real.pi=0:=(actualZeroInitialJacobiAtScalarRoot F hflag hd γ J hγ hJ hJ0 Real.pi (hFirst γ hγ).2.1).1
  have hlt:0<Real.pi/c:=div_pos Real.pi_pos hc
  have heq:Real.pi/c=Real.pi:=by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hbefore|hafter
    · exact (hFirst γ hγ).2.2 _ hlt hbefore ⟨J,hJ,hJ0,hzero,hJd⟩
    · exact hnon Real.pi Real.pi_pos hafter hπ
  exact unitCurvaturePhaseSpeed c hc heq

theorem actual_complex_affine_profile_interior {l d:ℕ} (hl:2≤l) (hd:2≤d)
    (special:Bool) (hls:special=true→3≤l) (F:SphereMetric (CIndex l)) (hF:ComplexStandardInvariant special F)
    (hflag:ScalarFlag d F) (hFirst:∀ γ,UnitGeodesic d F γ→FirstConjugateAt d F γ Real.pi)
    (s:ℝ) (hs:|s|<1):
    actualComplexPhi hl F s=1+deriv (actualComplexPhi hl F) 0*s:=by
  let φ:=actualComplexPhi hl F
  let b:=deriv φ 0
  let ψ:=fun r=>φ r-b*r
  let ψd:=fun r=>deriv φ r-b
  have hder (r:ℝ) (hr:|r|<1):HasDerivAt ψ (ψd r) r:=by
    exact ((actual_complex_profile_smooth hl F r hr).differentiableAt (by simp)).hasDerivAt.sub
      (by simpa using ((hasDerivAt_id r).const_mul b))
  have hODE (r:ℝ) (hr:|r|<1):ψ r-r*ψd r=1:=by
    have H:=actual_complex_normalized_speed_one hl hd special hls F hF hflag hFirst r hr
    unfold complexProfileC at H
    unfold ψ ψd φ
    linarith
  have h0:HasDerivAt ψ 0 0:=by simpa [ψd,b] using hder 0 (by norm_num)
  have hpos:=normalizedRadialProfile ψ ψd (fun r hr hr1=>hder r (by rwa [abs_of_pos hr]))
    (fun r hr hr1=>hODE r (by rwa [abs_of_pos hr])) h0
  let ξ:=fun r=>ψ (-r)
  let ξd:=fun r=>-ψd (-r)
  have hξ (r:ℝ) (hr:0<r) (hr1:r<1):HasDerivAt ξ (ξd r) r:=by
    have H:|(-r)|<1:=by rw [abs_neg,abs_of_pos hr];exact hr1
    convert (hder (-r) H).comp r ((hasDerivAt_id r).neg) using 1;ring
  have hξODE (r:ℝ) (hr:0<r) (hr1:r<1):ξ r-r*ξd r=1:=by
    have H:=hODE (-r) (by rw [abs_neg,abs_of_pos hr];exact hr1)
    unfold ξ ξd;linarith
  have hξ0:HasDerivAt ξ 0 0:=by
    have h00 : HasDerivAt ψ 0 ((-id : ℝ → ℝ) 0) := by simpa using h0
    simpa only [zero_mul] using h00.comp 0 ((hasDerivAt_id (0:ℝ)).neg)
  have hneg:=normalizedRadialProfile ξ ξd hξ hξODE hξ0
  by_cases h:0≤s
  · have H:=hpos s h (lt_of_le_of_lt (le_abs_self s) hs)
    unfold ψ at H;change φ s=1+b*s;linarith
  · have H:=hneg (-s) (by linarith) (by linarith [(abs_lt.mp hs).1])
    unfold ξ ψ at H;rw [neg_neg] at H
    change φ s=1+b*s;linarith

theorem actual_complex_profile_continuous {l:ℕ} (hl:2≤l) (F:SphereMetric (CIndex l)) (s:ℝ) (hs:|s|≤1):
    ContinuousAt (actualComplexPhi hl F) s:=by
  let p:=complexProfileRepresentative hl
  obtain ⟨hx,_,_,_⟩:=complex_base_pair hl
  obtain ⟨hp,hpU,_⟩:=complex_profile_representative hl s hs
  have hp0:p s≠0:=by intro H;unfold p at H;rw [H] at hpU;simp [dot] at hpU
  have hf:=(actualAmbientSupportSmooth F (complexBaseX hl) (p s) hx hp hp0).continuousAt
  have hc:Continuous p:=by unfold p complexProfileRepresentative;fun_prop
  exact hf.comp hc.continuousAt

theorem actual_complex_affine_profile_closed {l d:ℕ} (hl:2≤l) (hd:2≤d)
    (special:Bool) (hls:special=true→3≤l) (F:SphereMetric (CIndex l)) (hF:ComplexStandardInvariant special F)
    (hflag:ScalarFlag d F) (hFirst:∀ γ,UnitGeodesic d F γ→FirstConjugateAt d F γ Real.pi)
    (s:ℝ) (hs:|s|≤1):
    actualComplexPhi hl F s=1+deriv (actualComplexPhi hl F) 0*s:=by
  let φ:=actualComplexPhi hl F
  let b:=deriv φ 0
  let f:=fun t:ℝ=>φ (t*s)
  let g:=fun t:ℝ=>1+b*(t*s)
  have hf:ContinuousAt f 1:=by
    apply (actual_complex_profile_continuous hl F s hs).comp_of_eq (show ContinuousAt (fun t:ℝ=>t*s) 1 by fun_prop)
    simp
  have hg:Continuous g:=by unfold g;fun_prop
  let L:=𝓝[Set.Ioo (0:ℝ) 1] 1
  haveI:NeBot L:=by
    unfold L;rw [←mem_closure_iff_nhdsWithin_neBot,closure_Ioo (by norm_num : (0:ℝ)≠1)];norm_num
  have hfg:f=ᶠ[L] g:=by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hs':|t*s|<1:=by rw [abs_mul,abs_of_pos ht.1];nlinarith [abs_nonneg s,ht.1,ht.2]
    exact actual_complex_affine_profile_interior hl hd special hls F hF hflag hFirst (t*s) hs'
  have H:=tendsto_nhds_unique ((hf.tendsto.mono_left nhdsWithin_le_nhds).congr' hfg)
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  simpa [f,g,φ,b] using H

theorem actual_complex_normalized_support {l d:ℕ} (hl:2≤l) (hd:2≤d)
    (special:Bool) (hls:special=true→3≤l) (F:SphereMetric (CIndex l)) (hF:ComplexStandardInvariant special F)
    (hflag:ScalarFlag d F) (hFirst:∀ γ,UnitGeodesic d F γ→FirstConjugateAt d F γ Real.pi):
    ∃ b:ℝ,|b|<1 ∧ ∀ x p,OnSphere x→Tangent x p→support F.F x p=roundLength p+dot p (b • cVertical x):=by
  let b:=deriv (actualComplexPhi hl F) 0
  have hFpos (s:ℝ) (hs:|s|≤1):0<actualComplexPhi hl F s:=by
    obtain ⟨hx,_,_,_⟩:=complex_base_pair hl
    obtain ⟨hp,hpU,_⟩:=complex_profile_representative hl s hs
    have hp0:complexProfileRepresentative hl s≠0:=by intro H;rw [H] at hpU;simp [dot] at hpU
    exact supportPositiveAtTangent F _ _ hx hp hp0 (supportSetsBounded F _ _ hx hp hp0 _)
  have h1:=hFpos 1 (by norm_num)
  have h2:=hFpos (-1) (by norm_num)
  rw [actual_complex_affine_profile_closed hl hd special hls F hF hflag hFirst 1 (by norm_num)] at h1
  rw [actual_complex_affine_profile_closed hl hd special hls F hF hflag hFirst (-1) (by norm_num)] at h2
  refine ⟨b,abs_lt.mpr ⟨by linarith,by linarith⟩,?_⟩
  intro x p hx hp
  by_cases hp0:p=0
  · subst p
    simp [support,dot,roundLength]
    have hzero : Tangent x 0 := by simp [Tangent,dot]
    have he : {z : ℝ | ∃ y,Tangent x y ∧ F.F x y ≤ 1 ∧ z=0} = {0} := by
      ext z; constructor
      · rintro ⟨y,_,_,rfl⟩; rfl
      · intro h;exact ⟨0,hzero,by rw [F.zero _ hx];norm_num,h⟩
    rw [he,csSup_singleton]
  · rw [actual_complex_support_profile hl special hls F hF x p hx hp hp0]
    let R:=roundLength p
    have hR:=roundLengthPositive p hp0
    have hs:|dot (R⁻¹ • p) (cVertical x)|≤1:=complex_vertical_parameter_bound x _ hx (normalizedRoundDirection p hp0)
    rw [actual_complex_affine_profile_closed hl hd special hls F hF hflag hFirst _ hs,dotSmulLeft,dotSmulRight]
    change R*(1+b*(R⁻¹*dot p (cVertical x)))=R+b*dot p (cVertical x)
    have hn : R ≠ 0 := hR.ne'
    field_simp [hn]

theorem actual_complex_constant_support {l d:ℕ} (hl:2≤l) (hd:2≤d)
    (special:Bool) (hls:special=true→3≤l) (F:SphereMetric (CIndex l)) (hF:ComplexStandardInvariant special F)
    (hK:ConstantFlag d F 1):
    ∃ b:ℝ,|b|<1 ∧ ∀ x p,OnSphere x→Tangent x p→support F.F x p=roundLength p+dot p (b • cVertical x):=
  actual_complex_normalized_support hl hd special hls F hF (constantFlagToScalar F 1 hK)
    (fun γ hγ=>actualConstantFirstConjugatePi hd F hK γ hγ)

end
end HomogeneousRanders
