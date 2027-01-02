import HomogeneousRanders.ActualQuaternionicStrictCentralizer

/-! An orthogonal map preserving the actual dual support preserves
the actual primal Finsler metric, via the two genuine Legendre
maximizers. This works on the original quaternionic coordinate index. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem actualOrthogonalSupportPreservesNorm {ι : Type*} [Fintype ι]
    (F : SphereMetric ι)
    (R : Vec ι→ₗ[ℝ]Vec ι) (hR : ∀ u v,dot (R u) (R v)=dot u v)
    (hSupport : ∀ x p,OnSphere x→Tangent x p→support F.F (R x) (R p)=support F.F x p)
    (x y : Vec ι) (hx : OnSphere x) (hy : Tangent x y) :
    F.F (R x) (R y)=F.F x y := by
  have hi : Function.Injective R := by
    intro a b hab
    have he : R (a-b)=0 := by rw [map_sub,hab,sub_self]
    have hh := hR (a-b) (a-b)
    rw [he,show dot (0:Vec ι) 0=0 by simp [dot]] at hh
    exact sub_eq_zero.mp (roundDotSelfZero _ hh.symm)
  have hs := LinearMap.injective_iff_surjective.mp hi
  have hx' : OnSphere (R x) := by change dot (R x) (R x)=1;rwa [hR]
  have hy' : Tangent (R x) (R y) := by change dot (R x) (R y)=0;rwa [hR]
  by_cases hzero : y=0
  · rw [hzero,map_zero,F.zero _ hx',F.zero _ hx]
  have hyne : R y≠0 := fun h=>hzero (hi (h.trans (map_zero R).symm))
  let r := F.F x y
  have hr : 0<r := F.positive x y hx hy hzero
  let u := r⁻¹ • y
  have hu : Tangent x u := tangentScaled x y _ hy
  have hu1 : F.F x u=1 := by dsimp [u,r];rw [F.posHomogeneous x y _ hx hy (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']
  let p := primalMomentum F x u
  obtain ⟨hp,hpH,hpu⟩ := actualUnitMomentumLegendre F x u hx hu hu1
  have hpn : p≠0 := actualUnitMomentumNonzero F x u hx hu hu1
  have hRp : R p≠0 := fun he=>hpn (hi (he.trans (map_zero R).symm))
  have hRpT : Tangent (R x) (R p) := by change dot (R x) (R p)=0;rwa [hR]
  have hRpH : support F.F (R x) (R p)=1 := by
    rw [hSupport x p hx hp,hpH]
  have hpy : dot p y=r := by
    have he : r • u=y := by dsimp [u];rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    rw [←he,dotSmulRight,hpu,mul_one]
  have hfirst := primalSupportPairingBound F (R x) (R p) (R y) hx' hRpT hRp hy'
  rw [hR,hpy,hRpH,one_mul] at hfirst
  let s := F.F (R x) (R y)
  have hs0 : 0<s := F.positive (R x) (R y) hx' hy' hyne
  let v := s⁻¹ • R y
  have hv : Tangent (R x) v := tangentScaled (R x) (R y) _ hy'
  have hv1 : F.F (R x) v=1 := by dsimp [v,s];rw [F.posHomogeneous _ _ _ hx' hy' (inv_pos.mpr hs0),inv_mul_cancel₀ hs0.ne']
  let q := primalMomentum F (R x) v
  obtain ⟨hq,hqH,hqv⟩ := actualUnitMomentumLegendre F (R x) v hx' hv hv1
  have hqn : q≠0 := actualUnitMomentumNonzero F (R x) v hx' hv hv1
  obtain ⟨w,hw⟩ := hs q
  have hwt : Tangent x w := by change dot x w=0;rw [←hR x w,hw];exact hq
  have hwn : w≠0 := by intro h;apply hqn;rw [←hw,h,map_zero]
  have hwH : support F.F x w=1 := by
    rw [←hSupport x w hx hwt,hw,hqH]
  have hwy : dot w y=s := by
    have he : s • v=R y := by dsimp [v];rw [smul_smul,mul_inv_cancel₀ hs0.ne',one_smul]
    rw [←hR w y,hw,←he,dotSmulRight,hqv,mul_one]
  have hsecond := primalSupportPairingBound F x w y hx hwt hwn hy
  rw [hwy,hwH,one_mul] at hsecond
  exact le_antisymm hsecond hfirst


end
end HomogeneousRanders
