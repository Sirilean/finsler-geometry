import HomogeneousRanders.ActualQuaternionicConstantRigidity
/-! The higher-rank scalar branch needs only the actual common
first conjugate time pi, not constant flag curvature. The
original mixed isotropy field has first zero pi/c; every
zero-initial normal field vanishes at a true scalar conjugate
time. Thus c=1, and the original radial profile equation makes
support affine all the way to the closed momentum ball. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ContDiff
theorem actualNormalizedScalarMixedSpeedOne {k : ℕ}
    (hk : 2≤k) (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (hS : ScalarFlag (4*k-1) F)
    (hFirst : ∀ γ,UnitGeodesic (4*k-1) F γ → FirstConjugateAt (4*k-1) F γ Real.pi)
    (V : Vec (Fin 3)) (hV : dot V V<1) :
    phiC hk F V=1 := by
  let x := baseX (by omega : 1≤k)
  let e := baseE hk
  let v := imag3 V
  let n := mixedRepresentative hk v
  have hx : OnSphere x := quaternionicBaseXUnit _
  have hn1 : dot n n=1 := mixedRepresentativeUnit hk v (by rw [imag3Norm]; exact hV.le)
  have hnne : n≠0 := by intro h; rw [h] at hn1; simp [dot] at hn1
  have hv : Q4.Imaginary v := imag3Imaginary V
  have hvn : Q4.sqNorm v<1 := by rwa [imag3Norm]
  have hNv : qHerm (fromReal x) (fromReal n)=v := mixedRepresentativeMoment hk v
  have hn : Tangent x n := by
    change dot x n=0
    rw [←qHermRealPart,hNv]
    exact hv
  have hxe : qHerm (fromReal x) (fromReal e)=Q4.zero := qBasisOrthogonal hk
  have he : dot e e=1 := qBasisEUnit hk
  have hm : QuaternionicMixedParameters x n e v := ⟨hx,hn,hn1,hNv.symm,hv,hvn,hxe,he,rfl⟩
  obtain ⟨y,hyT,hy1,hmax⟩ := actualSupportMax F x n hx hn hnne
  have hds := (actualAmbientSupportSmooth F x n hx hn hnne).differentiableAt (by simp)
  have hy : DualVelocity F x n y := ⟨hyT,hy1,fun u hu =>
    (supportDifferentialAtActualMax F x n y hx hn hnne hyT hy1.le hmax hds u).trans (dotSwapActual u y)⟩
  obtain ⟨γ,hγ,hγ0,hγd⟩ := actualGlobalUnitGeodesic F hS.1 x y hx hyT hy1
  let ξ : Q4 := ⟨0,1,0,0⟩
  have hξ : Q4.Imaginary ξ := rfl
  have hξ1 : Q4.sqNorm ξ=1 := by norm_num [ξ,Q4.sqNorm,Q4.ip]
  let J := fun r => qIsotropyField (fromReal e) ξ (γ r)
  let c := phiC hk F (imagCoordinates v)
  obtain ⟨hc,hJ,hJ0,hJd,hzero,hnon⟩ := actualMixedIsotropyFirstZero hk F hF
    hS γ x n e y v ξ hγ hm hy hγ0 hγd hξ hξ1
  have hπ := (actualZeroInitialJacobiAtScalarRoot F hS (by omega) γ J hγ hJ hJ0
    Real.pi (hFirst γ hγ).2.1).1
  have hlt : 0<Real.pi/c := div_pos Real.pi_pos hc
  have heq : Real.pi/c=Real.pi := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hbefore|hafter
    · exact (hFirst γ hγ).2.2 _ hlt hbefore ⟨J,hJ,hJ0,hzero,hJd⟩
    · exact hnon Real.pi Real.pi_pos hafter hπ
  have hc1 : c=1 := unitCurvaturePhaseSpeed c hc heq
  have hVeq : imagCoordinates v=V := by
    funext i
    fin_cases i <;> simp [v,imag3,imagCoordinates]
  change phiC hk F (imagCoordinates v)=1 at hc1
  rwa [hVeq] at hc1


theorem actualNormalizedScalarInteriorProfileAffine {k : ℕ}
    (hk : 2≤k) (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (hS : ScalarFlag (4*k-1) F)
    (hFirst : ∀ γ,UnitGeodesic (4*k-1) F γ → FirstConjugateAt (4*k-1) F γ Real.pi) :
    ∀ v : Vec (Fin 3), dot v v<1 →
      phiFromSupport hk F v=1+dot (phiGrad hk F 0) v := by
  let Φ := phiFromSupport hk F
  let w := phiGrad hk F 0
  let e := localBasis (0:Fin 3)
  let ψ := fun r : ℝ => Φ (r • e)-dot (r • e) w
  let ψd := fun r : ℝ => dot e (phiGrad hk F (r • e))-dot e w
  have hscalar := actualMixedDScalar k hk F hF hS
  have hder : ∀ r, dot (r • e) (r • e)<1 → HasDerivAt ψ (ψd r) r := by
    intro r hr
    have hf := (mixedProfileSmoothAt hk F (r • e) hr).differentiableAt (by simp)
    have hline : HasDerivAt (fun t : ℝ => t • e) e r := by
      simpa using (hasDerivAt_id r).smul_const e
    have h1 := hf.hasFDerivAt.comp_hasDerivAt r hline
    have h2 := (dotCLM w).hasFDerivAt.comp_hasDerivAt r hline
    have h := h1.sub h2
    rw [phiGradientPairing] at h
    rw [show (⇑(dotCLM w)) = (fun u => dot u w) from funext (dotCLM_apply w)] at h
    exact h
  have h0 : HasDerivAt ψ 0 0 := by
    have h := hder 0 (by simp [dot])
    simpa [ψd,w] using h
  have hray : ∀ r : ℝ, 0<r → r<1 → dot (r • e) (r • e)<1 := by
    intro r hr hr1
    rw [dotSmulLeft,dotSmulRight,localBasisUnit,mul_one]
    nlinarith
  have hODE : ∀ r, 0<r → r<1 → ψ r-r*ψd r=1 := by
    intro r hr hr1
    have hc := actualNormalizedScalarMixedSpeedOne hk F hF hS hFirst (r • e) (hray r hr hr1)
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


theorem actualNormalizedScalarClosedProfileAffine {k : ℕ}
    (hk : 2≤k) (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (hS : ScalarFlag (4*k-1) F)
    (hFirst : ∀ γ,UnitGeodesic (4*k-1) F γ → FirstConjugateAt (4*k-1) F γ Real.pi) :
    ∀ v : Vec (Fin 3), dot v v≤1 →
      phiFromSupport hk F v=1+dot (phiGrad hk F 0) v := by
  intro v hv
  rcases lt_or_eq_of_le hv with hlt|heq
  · exact actualNormalizedScalarInteriorProfileAffine hk F hF hS hFirst v hlt
  · let f := fun t : ℝ => phiFromSupport hk F (t • v)
    let g := fun t : ℝ => 1+dot (phiGrad hk F 0) (t • v)
    have hf : ContinuousAt f 1 := by
      have hs : ContinuousAt (fun t : ℝ => t • v) 1 := continuous_id.continuousAt.smul continuousAt_const
      have hc : ContinuousAt (phiFromSupport hk F) ((1:ℝ) • v) := by simpa using phiSupportContinuousClosedBall hk F v hv
      exact ContinuousAt.comp (f:=fun t : ℝ => t • v) hc hs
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
      exact actualNormalizedScalarInteriorProfileAffine hk F hF hS hFirst (t • v) hinside
    have hlim := (hf.tendsto.mono_left nhdsWithin_le_nhds).congr' hfg
    have hh := tendsto_nhds_unique hlim (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    simpa [f,g] using hh


theorem actualNormalizedScalarHigherRankRigidity {k : ℕ}
    (hk : 2≤k) (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (hS : ScalarFlag (4*k-1) F)
    (hFirst : ∀ γ,UnitGeodesic (4*k-1) F γ → FirstConjugateAt (4*k-1) F γ Real.pi) : QuaternionicConclusion F := by
  let w := imag3 (phiGrad hk F 0)
  have hw : Q4.Imaginary w := imag3Imaginary _
  apply quaternionicConclusionFromUnitFormula (by omega : 1≤k) F w hw
  intro x n hx hn hnn
  let v := qHerm (fromReal x) (fromReal n)
  have hv : Q4.Imaginary v := qMomentImaginary x n hn
  have hvn : Q4.sqNorm v≤1 := unitMomentBound x n hx hnn
  have hvc : dot (imagCoordinates v) (imagCoordinates v)≤1 := by
    rwa [imagCoordinatesNorm v hv]
  rw [actualUnitSupportOrbitFormula hk F hF x n hx hn hnn]
  change phiFromSupport hk F (imagCoordinates v)=1+dot n (rightAct x w)
  rw [actualNormalizedScalarClosedProfileAffine hk F hF hS hFirst _ hvc,←qMomentPairingActual]
  have he : imagCoordinates w=phiGrad hk F 0 := by
    funext i
    fin_cases i <;> simp [w,imag3,imagCoordinates]
  rw [←he,imaginaryPairingCoordinates w v hw hv]
  simp [Q4.ip,mul_comm,v]


end
end HomogeneousRanders
