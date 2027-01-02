import HomogeneousRanders.ActualSpin9RoundReference

/-! Spin(9) branch of the actual homogeneous scalar-flag sphere theorem.
The Clifford rotation calculation supplies every round great circle
through an extremal direction; the real metric comparison proves it is
a unit F-geodesic; stabilizer equivariance forces the common endpoint
to be the antipode. No return then fixes both extreme support values. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Set Filter Topology

theorem spin9_common_endpoint_antipodal (F:SphereMetric Spin9Index) (hF:Spin9StandardInvariant F)
    (x z:Vec Spin9Index) (hx:OnSphere x) (hz:OnSphere z) (hzn:z≠x)
    (hEnd:∀ γ,UnitGeodesic 15 F γ→γ 0=x→γ Real.pi=z)
    (γ:ℝ→Vec Spin9Index) (hγ:UnitGeodesic 15 F γ) (hγ0:γ 0=x):
    z= -x:=by
  have hFix:∀ A:Matrix Spin9Index Spin9Index ℝ,Spin9Generated A→A.mulVec x=x→A.mulVec z=z:=by
    intro A hA hAx
    let D:=spin9Diffeomorphism A hA
    have hi:=spin9Diffeomorphism_isometry F hF A hA
    have hδ:=actualArbitraryIsometryUnitGeodesic F D hi γ hγ
    have hδ0:(fun t=>D.f (γ t)) 0=x:=by change A.mulVec (γ 0)=x;rw [hγ0,hAx]
    have hh:=hEnd _ hδ hδ0
    change A.mulVec (γ Real.pi)=z at hh
    rwa [hEnd γ hγ hγ0] at hh
  exact (spin9_stabilizer_fixed_points x z hx hz hFix).resolve_left hzn

theorem spin9_antipodal_phase_one (l:ℝ) (hl:0<l) (x n:Vec Spin9Index) (hx:OnSphere x)
    (hn:Tangent x n) (hnu:dot n n=1)
    (hπ:Real.cos (l*Real.pi) • x+Real.sin (l*Real.pi) • n= -x)
    (hNo:∀ t,0<t→t≤Real.pi→Real.cos (l*t) • x+Real.sin (l*t) • n≠x):
    l=1:=by
  have hcos:=congrArg (fun y=>dot x y) hπ
  change dot x x=1 at hx
  change dot x n=0 at hn
  dsimp only at hcos
  rw [dotAddRight,dotSmulRight,dotSmulRight,show -x = (-1:ℝ) • x by simp, dotSmulRight,hx,hn,mul_zero,add_zero,mul_one] at hcos
  have hsin:=congrArg (fun y=>dot n y) hπ
  dsimp only at hsin
  rw [dotAddRight,dotSmulRight,dotSmulRight,show -x = (-1:ℝ) • x by simp, dotSmulRight,dotSwapActual n x,hn,hnu,mul_zero,mul_one,zero_add,mul_zero] at hsin
  have hlt:l<2:=by
    by_contra! hge
    let t:=2*Real.pi/l
    have ht:0<t:=div_pos (by positivity) hl
    have htπ:t≤Real.pi:=(div_le_iff₀ hl).mpr (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hge)])
    have he:l*t=2*Real.pi:=by unfold t;field_simp [hl.ne']
    apply hNo t ht htπ
    rw [he,Real.cos_two_pi,Real.sin_two_pi,one_smul,zero_smul,add_zero]
  obtain ⟨k,hk⟩:=Real.sin_eq_zero_iff.mp hsin
  have hK:(k:ℝ)=l:=by
    apply mul_left_cancel₀ (ne_of_gt Real.pi_pos)
    simpa [mul_comm] using hk
  have hk0:0<k:=by exact_mod_cast (show (0:ℝ)<(k:ℝ) by rwa [hK])
  have hk2:k<2:=by exact_mod_cast (show (k:ℝ)<2 by rwa [hK])
  have hK1:k=1:=by omega
  rw [hK1,Int.cast_one] at hK
  exact hK.symm

theorem spin9_actual_normalized_support (F:SphereMetric Spin9Index) (hF:Spin9StandardInvariant F)
    (hAtlas:HasAtlas (ι:=Spin9Index) 15) (z:Vec Spin9Index) (hz:OnSphere z) (hzn:z≠spin9Base)
    (hEnd:∀ γ,UnitGeodesic 15 F γ→γ 0=spin9Base→γ Real.pi=z ∧
      ∀ t,0<t→t≤Real.pi→γ t≠spin9Base):
    ∀ x p,OnSphere x→Tangent x p→support F.F x p=roundLength p:=by
  obtain ⟨a,b,ha,ha1,hb,hb1,hbound⟩:=spin9_support_base_extrema F
  let L:=support F.F spin9Base a
  let U:=support F.F spin9Base b
  have han:a≠0:=by intro h;rw [h] at ha1;norm_num [dot] at ha1
  have hbn:b≠0:=by intro h;rw [h] at hb1;norm_num [dot] at hb1
  have hL:0<L:=supportPositiveAtTangent F spin9Base a spin9_base_unit ha han (supportSetsBounded F spin9Base a spin9_base_unit ha han a)
  have hU:0<U:=supportPositiveAtTangent F spin9Base b spin9_base_unit hb hbn (supportSetsBounded F spin9Base b spin9_base_unit hb hbn b)
  have hglobal:=spin9_support_extrema_global F hF a b hbound
  have hl:=spin9_support_lower_primal_upper F L hL (fun x p hx hp hpn=>(hglobal x p hx hp hpn).1)
  have hu:=spin9_support_upper_primal_lower F U hU (fun x p hx hp hpn=>(hglobal x p hx hp hpn).2)
  let γa:=fun t:ℝ=>Real.cos (L*t) • spin9Base+Real.sin (L*t) • a
  let γb:=fun t:ℝ=>Real.cos (U*t) • spin9Base+Real.sin (U*t) • b
  have hγa:=spin9_extremal_actual_geodesic F hF hAtlas L hL spin9Base a spin9_base_unit ha ha1 rfl (Or.inl hl)
  have hγb:=spin9_extremal_actual_geodesic F hF hAtlas U hU spin9Base b spin9_base_unit hb hb1 rfl (Or.inr hu)
  have hγa0:γa 0=spin9Base:=by simp [γa]
  have hγb0:γb 0=spin9Base:=by simp [γb]
  have hzanti:=spin9_common_endpoint_antipodal F hF spin9Base z spin9_base_unit hz hzn (fun γ hγ h0=>(hEnd γ hγ h0).1) γa hγa hγa0
  have hEnda:=hEnd γa hγa hγa0
  have hEndb:=hEnd γb hγb hγb0
  have hLa:L=1:=spin9_antipodal_phase_one L hL spin9Base a spin9_base_unit ha ha1 (hEnda.1.trans hzanti) hEnda.2
  have hUb:U=1:=spin9_antipodal_phase_one U hU spin9Base b spin9_base_unit hb hb1 (hEndb.1.trans hzanti) hEndb.2
  intro x p hx hp
  by_cases hpn:p=0
  · subst p
    apply exactSupFromMax
    · exact ⟨0,by simp [Tangent,dot],by rw [F.zero x hx];norm_num,by simp [roundLength,dot]⟩
    · rintro s ⟨y,hy,hy1,rfl⟩
      simp [roundLength,dot]
  have h:=hglobal x p hx hp hpn
  change L*roundLength p≤support F.F x p ∧ support F.F x p≤U*roundLength p at h
  rw [hLa,hUb,one_mul] at h
  exact le_antisymm h.2 h.1

theorem spin9_actual_scalar_support (F:SphereMetric Spin9Index) (hF:Spin9StandardInvariant F)
    (hflag:ScalarFlag 15 F):
    ∃ s>0,∀ x p,OnSphere x→Tangent x p→support F.F x p=s*roundLength p:=by
  obtain ⟨s,hs,z,hz,hzn,hG,hAll,hEnd⟩:=actualHomogeneousScalarNormalization (by omega:3≤15)
    spin9IndexEquiv F hflag (spin9Standard_homogeneous F hF) spin9Base spin9_base_unit
  let G:=actualScaledSphereMetric F s hs
  have hFG:Spin9StandardInvariant G:=by
    intro a b ha hb hab t x y hx hy
    change s*F.F ((spin9SimpleRotation a b t).mulVec x) ((spin9SimpleRotation a b t).mulVec y)=s*F.F x y
    rw [hF a b ha hb hab t x y hx hy]
  have hS:=spin9_actual_normalized_support G hFG hG.1 z hz hzn hEnd
  refine ⟨s,hs,?_⟩
  intro x p hx hp
  have hh:=hS x p hx hp
  rw [actualSupportMetricScale F s hs x p hx hp] at hh
  have he:=congrArg (fun r:ℝ=>s*r) hh
  dsimp only at he
  rw [←mul_assoc,mul_inv_cancel₀ hs.ne',one_mul] at he
  exact he

end
end HomogeneousRanders
