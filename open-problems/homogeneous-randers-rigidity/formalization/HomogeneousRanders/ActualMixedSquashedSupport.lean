import HomogeneousRanders.ActualMixedSquashedProfile

/-! Extend the genuine radial square profile to the closed momentum
ball. Its positive sign is fixed by the average of opposite actual
support values. The center and boundary inequalities and the wind
bound follow from true positive support, not independent premises. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped BigOperators

theorem actualPhiPositiveClosed {k : ℕ} (hk : 2≤k) (F : SphereMetric (QIndex k))
    (v : Vec (Fin 3)) (hv : dot v v≤1) : 0<phiFromSupport hk F v := by
  let x := baseX (by omega : 1≤k)
  let p := mixedRepresentative hk (imag3 v)
  have hx : OnSphere x := quaternionicBaseXUnit _
  have hnorm : dot p p=1 := mixedRepresentativeUnit hk (imag3 v) (by rw [imag3Norm];exact hv)
  have hpn : p≠0 := by intro h;rw [h] at hnorm;simp [dot] at hnorm
  have hp : Tangent x p := by
    change dot x p=0
    rw [←qHermRealPart,mixedRepresentativeMoment]
    exact imag3Imaginary v
  simpa only [p,mixedRepresentative,imag3Norm,phiFromSupport,x] using supportPositiveAtTangent F x p hx hp hpn (supportSetsBounded F x p hx hp hpn p)

theorem actualCenteredProfileEvenClosed {k : ℕ} (hk : 2≤k)
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (hscalar : ∀ v : Vec (Fin 3),dot v v<1→∃ d : ℝ,mixedD hk F v=d • (1:Matrix (Fin 3) (Fin 3) ℝ))
    (v : Vec (Fin 3)) (hv : dot v v≤1) :
    phiFromSupport hk F v-dot v (phiGrad hk F 0)=
      phiFromSupport hk F (-v)-dot (-v) (phiGrad hk F 0) := by
  rcases lt_or_eq_of_le hv with hlt|heq
  · by_cases hzero : v=0
    · simp [hzero]
    · let r := roundLength v
      have hr := roundLengthPositive v hzero
      have hr2 : r^2=dot v v := Real.sq_sqrt (roundDotSelfNonneg v)
      have hr1 : r<1 := by nlinarith
      have hneg : roundLength (-v)=r := by unfold r roundLength;simp [dot]
      exact (actualRadialProfileEqualRadius hk F hF hscalar v (-v) r hr hr1 rfl hneg).symm
  · let f := fun t : ℝ=>phiFromSupport hk F (t • v)-dot (t • v) (phiGrad hk F 0)
    let g := fun t : ℝ=>phiFromSupport hk F (-(t • v))-dot (-(t • v)) (phiGrad hk F 0)
    have hn : dot (-v) (-v)≤1 := by simpa [dot] using hv
    have hf : ContinuousAt f 1 := by
      apply ContinuousAt.sub
      · refine ContinuousAt.comp (g := phiFromSupport hk F) (f := fun t : ℝ => t • v) ?_ ?_
        · simpa using phiSupportContinuousClosedBall hk F v hv
        · fun_prop
      · unfold dot; fun_prop
    have hg : ContinuousAt g 1 := by
      apply ContinuousAt.sub
      · refine ContinuousAt.comp (g := phiFromSupport hk F) (f := fun t : ℝ => -(t • v)) ?_ ?_
        · simpa using phiSupportContinuousClosedBall hk F (-v) hn
        · fun_prop
      · unfold dot; fun_prop
    let l := nhdsWithin (1:ℝ) (Ioo 0 1)
    haveI : NeBot l := by
      unfold l;rw [←mem_closure_iff_nhdsWithin_neBot,closure_Ioo (by norm_num : (0:ℝ)≠1)];norm_num
    have hfg : f=ᶠ[l] g := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hi : dot (t • v) (t • v)<1 := by rw [dotSmulLeft,dotSmulRight,heq,mul_one];nlinarith [ht.1,ht.2]
      have hv0 : t • v≠0 := by
        intro h;rw [h] at hi
        have hn := congrArg (fun w=>dot w w) h
        dsimp only at hn
        rw [dotSmulLeft,dotSmulRight,heq,mul_one] at hn
        simp [dot] at hn
        nlinarith [ht.1]
      let r := roundLength (t • v)
      have hr := roundLengthPositive _ hv0
      have hr2 : r^2=dot (t • v) (t • v) := Real.sq_sqrt (roundDotSelfNonneg _)
      have hr1 : r<1 := by nlinarith
      exact (actualRadialProfileEqualRadius hk F hF hscalar (t • v) (-(t • v)) r hr hr1 rfl
        (by unfold r roundLength;simp [dot])).symm
    simpa [f,g] using tendsto_nhds_unique
      ((hf.tendsto.mono_left nhdsWithin_le_nhds).congr' hfg)
      (hg.tendsto.mono_left nhdsWithin_le_nhds)

theorem actualCenteredProfilePositiveClosed {k : ℕ} (hk : 2≤k)
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (hscalar : ∀ v : Vec (Fin 3),dot v v<1→∃ d : ℝ,mixedD hk F v=d • (1:Matrix (Fin 3) (Fin 3) ℝ))
    (v : Vec (Fin 3)) (hv : dot v v≤1) :
    0<phiFromSupport hk F v-dot v (phiGrad hk F 0) := by
  have h := actualCenteredProfileEvenClosed hk F hF hscalar v hv
  have hpos := actualPhiPositiveClosed hk F v hv
  have hneg := actualPhiPositiveClosed hk F (-v) (by simpa [dot] using hv)
  have hlin : dot (-v) (phiGrad hk F 0)= -dot v (phiGrad hk F 0) := by simp [dot,Finset.sum_neg_distrib]
  rw [hlin] at h
  linarith

theorem actualSquashedClosedProfile {k : ℕ} (hk : 2≤k) (F : SphereMetric (QIndex k))
    (hF : SpInvariant F)
    (hscalar : ∀ v : Vec (Fin 3),dot v v<1→∃ d : ℝ,mixedD hk F v=d • (1:Matrix (Fin 3) (Fin 3) ℝ)) :
    ∃ a τ : ℝ,0<a ∧ 0<a+τ ∧ dot (phiGrad hk F 0) (phiGrad hk F 0)<a+τ ∧
      ∀ v : Vec (Fin 3),dot v v≤1→
        phiFromSupport hk F v=Real.sqrt (a+τ*dot v v)+dot (phiGrad hk F 0) v := by
  obtain ⟨a,τ,hψ⟩ := actualSquashedProfileSquare hk F hF hscalar
  let e := localBasis (0:Fin 3)
  let w := phiGrad hk F 0
  let f := fun v : Vec (Fin 3)=>phiFromSupport hk F v-dot v w
  have hf : ∀ v,dot v v≤1→ContinuousAt f v := by
    intro v hv
    apply (phiSupportContinuousClosedBall hk F v hv).sub
    simpa only [dotCLM_apply] using (show ContinuousAt (fun x => dotCLM w x) v from (dotCLM w).continuous.continuousAt)
  have hInterior : ∀ v,dot v v<1→v≠0→(f v)^2=a+τ*dot v v := by
    intro v hv hvN
    let r := roundLength v
    have hr := roundLengthPositive v hvN
    have hr2 : r^2=dot v v := Real.sq_sqrt (roundDotSelfNonneg v)
    have hr1 : r<1 := by nlinarith
    have he : roundLength (r • e)=r := by unfold roundLength e;rw [dotSmulLeft,dotSmulRight,localBasisUnit,mul_one,←sq,Real.sqrt_sq_eq_abs,abs_of_pos hr]
    have h := actualRadialProfileEqualRadius hk F hF hscalar _ v r hr hr1 he rfl
    change f v=actualCenteredRadialProfile hk F r at h
    rw [h,hψ r hr hr1,hr2]
  have hZero : (f 0)^2=a := by
    let g := fun t : ℝ=>(f (t • e))^2
    let h := fun t : ℝ=>a+τ*t^2
    have hg : ContinuousAt g 0 := by
      apply ContinuousAt.pow
      refine ContinuousAt.comp (g := f) (f := fun t : ℝ => t • e) ?_ ?_
      · apply hf; simp [dot]
      · fun_prop
    have hh : Continuous h := by unfold h;fun_prop
    let l := nhdsWithin (0:ℝ) (Ioo 0 1)
    haveI : NeBot l := by unfold l;rw [←mem_closure_iff_nhdsWithin_neBot,closure_Ioo (by norm_num : (0:ℝ)≠1)];norm_num
    have he : g=ᶠ[l] h := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hn : t • e≠0 := smul_ne_zero ht.1.ne' (by unfold e;intro he;have h:=localBasisUnit (0:Fin 3);rw [he] at h;norm_num [dot] at h)
      have hq : dot (t • e) (t • e)=t^2 := by rw [dotSmulLeft,dotSmulRight,localBasisUnit,mul_one];ring
      have hi : dot (t • e) (t • e)<1 := by rw [hq];nlinarith [ht.1,ht.2]
      exact (hInterior _ hi hn).trans (by rw [hq])
    simpa [g,h] using tendsto_nhds_unique
      ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' he)
      (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hClosed : ∀ v,dot v v≤1→(f v)^2=a+τ*dot v v := by
    intro v hv
    by_cases hz : v=0
    · subst v;simpa [dot] using hZero
    rcases lt_or_eq_of_le hv with hlt|heq
    · exact hInterior v hlt hz
    · let g := fun t : ℝ=>(f (t • v))^2
      let h := fun t : ℝ=>a+τ*t^2
      have hg : ContinuousAt g 1 := by
        apply ContinuousAt.pow
        refine ContinuousAt.comp (g := f) (f := fun t : ℝ => t • v) ?_ ?_
        · apply hf; simpa using hv
        · fun_prop
      have hh : Continuous h := by unfold h;fun_prop
      let l := nhdsWithin (1:ℝ) (Ioo 0 1)
      haveI : NeBot l := by unfold l;rw [←mem_closure_iff_nhdsWithin_neBot,closure_Ioo (by norm_num : (0:ℝ)≠1)];norm_num
      have he : g=ᶠ[l] h := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hn : t • v≠0 := smul_ne_zero ht.1.ne' hz
        have hq : dot (t • v) (t • v)=t^2 := by rw [dotSmulLeft,dotSmulRight,heq,mul_one];ring
        have hi : dot (t • v) (t • v)<1 := by rw [hq];nlinarith [ht.1,ht.2]
        exact (hInterior _ hi hn).trans (by rw [hq])
      have hlim := tendsto_nhds_unique ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' he)
        (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      simpa [g,h,heq] using hlim
  have hpos : ∀ v,dot v v≤1→0<f v := actualCenteredProfilePositiveClosed hk F hF hscalar
  have ha : 0<a := hZero ▸ pow_pos (hpos 0 (by simp [dot])) 2
  have haτ : 0<a+τ := by
    have he := hClosed e (by rw [localBasisUnit])
    rw [localBasisUnit,mul_one] at he
    exact he ▸ pow_pos (hpos e (by rw [localBasisUnit])) 2
  have hFormula : ∀ v,dot v v≤1→phiFromSupport hk F v=Real.sqrt (a+τ*dot v v)+dot w v := by
    intro v hv
    have h := hClosed v hv
    have hsqrt : Real.sqrt (a+τ*dot v v)=f v := by
      rw [←h,Real.sqrt_sq_eq_abs,abs_of_pos (hpos v hv)]
    rw [hsqrt,dotSwapActual w v]
    unfold f
    ring
  have hw : dot w w<a+τ := by
    by_cases hw0 : w=0
    · simp [hw0,dot,haτ]
    · let R := roundLength w
      let v := -(R⁻¹ • w)
      have hR := roundLengthPositive w hw0
      have hv : dot v v=1 := by unfold v;simpa [dot] using normalizedRoundDirection w hw0
      have hvp := actualPhiPositiveClosed hk F v hv.le
      rw [hFormula v hv.le,hv,mul_one] at hvp
      have hpair : dot w v= -R := by
        unfold v
        rw [←neg_one_smul ℝ (R⁻¹ • w),dotSmulRight,dotSmulRight]
        have hR2 : R^2=dot w w := Real.sq_sqrt (roundDotSelfNonneg w)
        rw [←hR2]
        field_simp [hR.ne']
      rw [hpair] at hvp
      have hR2 : R^2=dot w w := Real.sq_sqrt (roundDotSelfNonneg w)
      nlinarith [Real.sq_sqrt haτ.le,Real.sqrt_nonneg (a+τ)]
  exact ⟨a,τ,ha,haτ,hw,hFormula⟩


theorem actualSquashedSupportFromDScalar {k : ℕ} (hk : 2≤k)
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (hscalar : ∀ v : Vec (Fin 3),dot v v<1→∃ d : ℝ,mixedD hk F v=d • (1:Matrix (Fin 3) (Fin 3) ℝ)) :
    ∃ (a τ : ℝ) (w : Q4), 0<a ∧ 0<a+τ ∧
      Q4.Imaginary w ∧ Q4.sqNorm w<a+τ ∧
      ∀ x p,OnSphere x→Tangent x p→
        support F.F x p=
          Real.sqrt (a*dot p p+τ*Q4.sqNorm (qHerm (fromReal x) (fromReal p)))+
            dot p (rightAct x w) := by
  obtain ⟨a,τ,ha,haτ,hw,hφ⟩ := actualSquashedClosedProfile hk F hF hscalar
  let w := imag3 (phiGrad hk F 0)
  have hwImag : Q4.Imaginary w := imag3Imaginary _
  have hwB : Q4.sqNorm w<a+τ := by unfold w; rwa [imag3Norm]
  have hUnit : ∀ x n,OnSphere x→Tangent x n→dot n n=1→
      support F.F x n=Real.sqrt (a+τ*Q4.sqNorm (qHerm (fromReal x) (fromReal n)))+
        dot n (rightAct x w) := by
    intro x n hx hn hnn
    let v := qHerm (fromReal x) (fromReal n)
    have hv : Q4.Imaginary v := qMomentImaginary x n hn
    have hvr : Q4.sqNorm v≤1 := unitMomentBound x n hx hnn
    have hvc : dot (imagCoordinates v) (imagCoordinates v)≤1 := by rwa [imagCoordinatesNorm v hv]
    rw [actualUnitSupportOrbitFormula hk F hF x n hx hn hnn]
    change phiFromSupport hk F (imagCoordinates v)=_
    rw [hφ _ hvc,imagCoordinatesNorm v hv,←qMomentPairingActual]
    change _ + dot (phiGrad hk F 0) (imagCoordinates v) = _ + Q4.ip v w
    rw [dotSwapActual]
    simp [v,dot,imagCoordinates,w,imag3,Q4.ip,Fin.sum_univ_succ,add_assoc]
  refine ⟨a,τ,w,ha,haτ,hwImag,hwB,?_⟩
  intro x p hx hp
  by_cases hpn : p=0
  · subst p
    have hs : support F.F x 0=0 := by
      unfold support
      apply exactSupFromMax
      · exact ⟨0,by simp [Tangent,dot],by rw [F.zero x hx];norm_num,by simp [dot]⟩
      · rintro z ⟨y,hy,hY,rfl⟩;simp [dot]
    rw [hs]
    simp [dot,fromReal,qHerm,Q4.sqNorm,Q4.mul,qSum,Q4.ip]
  · let R := roundLength p
    let n := R⁻¹ • p
    have hR : 0<R := roundLengthPositive p hpn
    have hn : Tangent x n := tangentScaled x p _ hp
    have hnn : dot n n=1 := normalizedRoundDirection p hpn
    have hnN : n≠0 := smul_ne_zero (inv_ne_zero hR.ne') hpn
    have he : R • n=p := by unfold n;rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul]
    have hm := supportHomogeneousPositive F x n R hR hx hn hnN
    rw [he,hUnit x n hx hn hnn] at hm
    have hpp : dot p p=R^2 := (Real.sq_sqrt (roundDotSelfNonneg p)).symm
    have hq : qHerm (fromReal x) (fromReal p)=Q4.scale R (qHerm (fromReal x) (fromReal n)) := by
      rw [←he,qHermScaleRealRight]
    have hpw : dot p (rightAct x w)=R*dot n (rightAct x w) := by rw [←he,dotSmulLeft]
    rw [hpp,hq,qScaleNormSquare,hpw]
    have he' : a*R^2+τ*(R^2*Q4.sqNorm (qHerm (fromReal x) (fromReal n)))=
      R^2*(a+τ*Q4.sqNorm (qHerm (fromReal x) (fromReal n))) := by ring
    rw [he']
    rw [Real.sqrt_mul (sq_nonneg R),Real.sqrt_sq_eq_abs,abs_of_pos hR]
    linarith [hm]

end
end HomogeneousRanders
