import HomogeneousRanders.ActualConstantMixedSpeed

/-! The actual interior profile is affine with unit constant term.
Continuity of the genuine support extends the result to the pure
vertical boundary of the momentum ball. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ContDiff

theorem actualConstantInteriorProfileAffine {k : ℕ}
    (hk : 2≤k) (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (hK : ConstantFlag (4*k-1) F 1) :
    ∀ v : Vec (Fin 3), dot v v<1 →
      phiFromSupport hk F v=1+dot (phiGrad hk F 0) v := by
  let Φ := phiFromSupport hk F
  let w := phiGrad hk F 0
  let e := localBasis (0:Fin 3)
  let ψ := fun r : ℝ => Φ (r • e)-dot (r • e) w
  let ψd := fun r : ℝ => dot e (phiGrad hk F (r • e))-dot e w
  have hscalar := actualMixedDScalar k hk F hF (constantFlagToScalar F 1 hK)
  have hder : ∀ r, dot (r • e) (r • e)<1 → HasDerivAt ψ (ψd r) r := by
    intro r hr
    have hf := (mixedProfileSmoothAt hk F (r • e) hr).differentiableAt (by simp)
    have hline : HasDerivAt (fun t : ℝ => t • e) e r := by
      simpa using (hasDerivAt_id r).smul_const e
    have h1 := hf.hasFDerivAt.comp_hasDerivAt r hline
    have h2 := (dotCLM w).hasFDerivAt.comp_hasDerivAt r hline
    have h := h1.sub h2
    rw [phiGradientPairing,dotCLM_apply] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => by simp [ψ,Φ,dotCLM_apply,dotSmulLeft]))
  have h0 : HasDerivAt ψ 0 0 := by
    have h := hder 0 (by simp [dot])
    simpa [ψd,w] using h
  have hray : ∀ r : ℝ, 0<r → r<1 → dot (r • e) (r • e)<1 := by
    intro r hr hr1
    rw [dotSmulLeft,dotSmulRight,show dot e e=1 from localBasisUnit _,mul_one]
    nlinarith
  have hODE : ∀ r, 0<r → r<1 → ψ r-r*ψd r=1 := by
    intro r hr hr1
    have hc := actualConstantMixedSpeedOne hk F hF hK (r • e) (hray r hr hr1)
    unfold phiC at hc
    unfold ψ ψd
    rw [dotSmulLeft] at hc
    rw [dotSmulLeft]
    unfold Φ
    linarith
  have hψ := normalizedRadialProfile ψ ψd (fun r hr hr1 => hder r (hray r hr hr1)) hODE h0
  intro v hv
  by_cases hzero : v=0
  · have h := hψ 0 (by norm_num) (by norm_num)
    subst v
    simpa [ψ,Φ,w,dot] using h
  · let r := roundLength v
    have hr : 0<r := roundLengthPositive v hzero
    have hr2 : r^2=dot v v := Real.sq_sqrt (roundDotSelfNonneg v)
    have hr1 : r<1 := by nlinarith
    have heR : roundLength (r • e)=r := by
      unfold roundLength e
      rw [dotSmulLeft,dotSmulRight,localBasisUnit,mul_one,←sq,Real.sqrt_sq_eq_abs,abs_of_pos hr]
    have h := actualRadialProfileEqualRadius hk F hF hscalar (r • e) v r hr hr1 heR rfl
    change Φ v-dot v w=ψ r at h
    rw [hψ r hr.le hr1] at h
    rw [dotSwapActual w v]
    linarith

theorem phiSupportContinuousClosedBall {k : ℕ}
    (hk : 2≤k) (F : SphereMetric (QIndex k))
    (v : Vec (Fin 3)) (hv : dot v v≤1) :
    ContinuousAt (phiFromSupport hk F) v := by
  let x := baseX (by omega : 1≤k)
  let e := baseE hk
  let P := fun z : Vec (Fin 3) => rightAct x (imag3 z)+Real.sqrt (1-dot z z) • e
  have hx : OnSphere x := quaternionicBaseXUnit _
  have hnorm : dot (P v) (P v)=1 := by
    have h := mixedRepresentativeUnit hk (imag3 v) (by rw [imag3Norm]; exact hv)
    simpa [P,mixedRepresentative,imag3Norm] using h
  have hpn : P v≠0 := by intro h; rw [h] at hnorm; simp [dot] at hnorm
  have hT : Tangent x (P v) := by
    have h := mixedRepresentativeMoment hk (imag3 v)
    unfold mixedRepresentative at h
    rw [imag3Norm] at h
    change qHerm (fromReal x) (fromReal (P v))=imag3 v at h
    change dot x (P v)=0
    rw [←qHermRealPart,h]
    rfl
  have hS := (actualAmbientSupportSmooth F x (P v) hx hT hpn).continuousAt
  have hP : Continuous P := by
    unfold P
    apply Continuous.add
    · apply continuous_pi
      rintro ⟨i,j⟩
      fin_cases j <;> norm_num [rightAct,imag3,toReal,Q4.mul] <;> fun_prop
    · unfold dot; fun_prop
  exact hS.comp (f := P) hP.continuousAt

theorem actualConstantClosedProfileAffine {k : ℕ}
    (hk : 2≤k) (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (hK : ConstantFlag (4*k-1) F 1) :
    ∀ v : Vec (Fin 3), dot v v≤1 →
      phiFromSupport hk F v=1+dot (phiGrad hk F 0) v := by
  intro v hv
  rcases lt_or_eq_of_le hv with hlt|heq
  · exact actualConstantInteriorProfileAffine hk F hF hK v hlt
  · let f := fun t : ℝ => phiFromSupport hk F (t • v)
    let g := fun t : ℝ => 1+dot (phiGrad hk F 0) (t • v)
    have hf : ContinuousAt f 1 := by
      have h : ContinuousAt (phiFromSupport hk F) ((1:ℝ) • v) := by simpa using phiSupportContinuousClosedBall hk F v hv
      exact h.comp (f := fun t : ℝ => t • v) (by fun_prop)
    have hg : Continuous g := by unfold g dot; fun_prop
    let l := nhdsWithin (1:ℝ) (Set.Ioo 0 1)
    have hne : NeBot l := by
      unfold l
      rw [←mem_closure_iff_nhdsWithin_neBot,closure_Ioo (by norm_num : (0:ℝ)≠1)]
      norm_num
    haveI := hne
    have hfg : f=ᶠ[l] g := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hinside : dot (t • v) (t • v)<1 := by
        rw [dotSmulLeft,dotSmulRight,heq,mul_one]
        nlinarith [ht.1,ht.2]
      exact actualConstantInteriorProfileAffine hk F hF hK (t • v) hinside
    have hlim := (hf.tendsto.mono_left nhdsWithin_le_nhds).congr' hfg
    have hh := tendsto_nhds_unique hlim (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    simpa [f,g] using hh

end
end HomogeneousRanders
