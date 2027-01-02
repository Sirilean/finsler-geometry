import HomogeneousRanders.ActualMixedPhaseReconstruction

/-! The actual mixed isotropy Killing field first vanishes at
π/c, directly from the reconstructed physical geodesic. This
does not yet identify that zero with the common first conjugate
time for all directions. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem actualMixedLineMomentPhase {k : ℕ}
    (x n e : Vec (QIndex k)) (v : Q4)
    (hm : QuaternionicMixedParameters x n e v)
    (c t : ℝ) (q : Q4) :
    qHerm (fromReal e) (fromReal (rightAct
      (Real.cos (c*t) • x+Real.sin (c*t) • n) q))=
      Q4.scale (Real.sqrt (1-Q4.sqNorm v)*Real.sin (c*t)) q := by
  obtain ⟨hx,hn,hn1,hv,hvi,hvn,hex,he,hdecomp⟩ := hm
  have hex' : qHerm (fromReal e) (fromReal x)=Q4.zero := by
    rw [←qHermConj,hex,Q4.conjZero]
  have hee : qHerm (fromReal e) (fromReal e)=Q4.one := qHermUnitFromSphere e he
  have hen : qHerm (fromReal e) (fromReal n)=Q4.realQ (Real.sqrt (1-Q4.sqNorm v)) := by
    rw [hdecomp,qHermAddRealRight,qHermRightActionActual,qHermScaleRealRight,hex',hee]
    apply Q4.extCoordinates <;> simp [Q4.mul,Q4.scale,Q4.add,Q4.realQ,Q4.zero,Q4.one]
  rw [qHermRightActionActual,qHermAddRealRight,qHermScaleRealRight,qHermScaleRealRight,hex',hen]
  apply Q4.extCoordinates <;> simp only [Q4.mul,Q4.scale,Q4.add,Q4.realQ,Q4.zero,Q4.one] <;> ring

theorem actualMixedIsotropyFirstZero {k : ℕ}
    (hk : 2≤k) (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (hflag : ScalarFlag (4*k-1) F)
    (γ : ℝ → Vec (QIndex k)) (x n e y : Vec (QIndex k)) (v ξ : Q4)
    (hγ : UnitGeodesic (4*k-1) F γ)
    (hm : QuaternionicMixedParameters x n e v)
    (hy : DualVelocity F x n y) (hγ0 : γ 0=x) (hγd : deriv γ 0=y)
    (hξ : Q4.Imaginary ξ) (hξ1 : Q4.sqNorm ξ=1) :
    let c := phiC hk F (imagCoordinates v)
    let J := fun t => qIsotropyField (fromReal e) ξ (γ t)
    0<c ∧ NormalJacobi (4*k-1) F γ J ∧ J 0=0 ∧ deriv J 0≠0 ∧
    J (Real.pi/c)=0 ∧ ∀ t, 0<t → t<Real.pi/c → J t≠0 := by
  have hmCopy := hm
  have hip : Q4.ip ξ ξ = 1 := hξ1
  let c := phiC hk F (imagCoordinates v)
  let J := fun t => qIsotropyField (fromReal e) ξ (γ t)
  obtain ⟨hx,hn,hn1,hv,hvi,hvn,hex,he,hdecomp⟩ := hm
  have hee : qHerm (fromReal e) (fromReal e)=Q4.one := qHermUnitFromSphere e he
  have hzero : qHerm (fromReal e) (fromReal (γ 0))=Q4.zero := by
    rw [hγ0,←qHermConj,hex,Q4.conjZero]
  have hvm : dot (imagCoordinates v) (imagCoordinates v)<1 := by
    rw [imagCoordinatesNorm v hvi]
    exact hvn
  have hc : 0<c := actualMixedCPositive hk F hF _ hvm
  have hJ := actualNormalJacobiUnitIsotropy F hF _ hflag.1 (fromReal e) hee ξ hξ hξ1 γ hγ hzero
  have hj0 : J 0=0 := qIsotropyVanishing (fromReal e) (γ 0) ξ hzero
  have hjd : deriv J 0=qIsotropyField (fromReal e) ξ y := by
    have h := (hγ.1.differentiable (by simp) 0).hasDerivAt
    rw [hγd] at h
    exact (actualIsotropyFieldDerivative (fromReal e) ξ γ y h).deriv
  have hvm' : dot (momentCoordinates x n) (momentCoordinates x n)<1 := by
    unfold momentCoordinates
    rwa [←hv]
  have hvel := actualMixedHorizontalVelocity hk F hF x n e y v hx hn hn1 hee hex hy hvm' hdecomp
  have heq : momentCoordinates x n=imagCoordinates v := by unfold momentCoordinates; rw [←hv]
  rw [heq] at hvel
  have hpositive : 0<c*Real.sqrt (1-Q4.sqNorm v) := mul_pos hc (Real.sqrt_pos.mpr (sub_pos.mpr hvn))
  have hjdn : deriv J 0≠0 := by
    intro heq
    have hh := qIsotropyRoundGram (fromReal e) hee y ξ ξ
    rw [←hjd,heq,hvel,hip] at hh
    change dot (0:Vec (QIndex k)) 0 = Q4.sqNorm (Q4.realQ (c * Real.sqrt (1-Q4.sqNorm v))) * 1 at hh
    simp [dot,Q4.realQ,Q4.sqNorm,Q4.ip,Q4.scale,Q4.one] at hh
    exact hpositive.ne' (mul_eq_zero.mpr hh)
  obtain ⟨q,hq0,hqn,hcurve⟩ := actualMixedPhaseFromScalarFlag hk F hF hflag γ x n e y v hγ hmCopy hy hγ0 hγd
  have hM : ∀ t, qHerm (fromReal e) (fromReal (γ t))=
      Q4.scale (Real.sqrt (1-Q4.sqNorm v)*Real.sin (c*t)) (q t) := by
    intro t
    rw [hcurve t]
    exact actualMixedLineMomentPhase x n e v hmCopy c t (q t)
  have hJnorm : ∀ t, dot (J t) (J t)=
      (Real.sqrt (1-Q4.sqNorm v)*Real.sin (c*t))^2 := by
    intro t
    unfold J
    rw [qIsotropyRoundGram _ hee,hM t,qScaleNormSquare,hqn t,hip,mul_one,mul_one]
  refine ⟨hc,hJ,hj0,hjdn,?_,?_⟩
  · apply roundDotSelfZero
    rw [hJnorm]
    have ht : c*(Real.pi/c)=Real.pi := by field_simp [ne_of_gt hc]
    rw [ht,Real.sin_pi,mul_zero,zero_pow (by norm_num)]
  · intro t ht htc hJt
    have hct : 0<c*t := mul_pos hc ht
    have hct' : c*t<Real.pi := by rw [mul_comm]; exact (lt_div_iff₀ hc).mp htc
    have hpos : 0<Real.sqrt (1-Q4.sqNorm v)*Real.sin (c*t) :=
      mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr hvn)) (Real.sin_pos_of_pos_of_lt_pi hct hct')
    have hh := hJnorm t
    change J t = 0 at hJt
    rw [hJt,show dot (0:Vec (QIndex k)) 0=0 by simp [dot]] at hh
    exact (pow_ne_zero 2 hpos.ne') hh.symm

end
end HomogeneousRanders
