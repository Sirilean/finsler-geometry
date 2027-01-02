import HomogeneousRanders.ActualSpin9Stabilizer
import HomogeneousRanders.ActualSU2CriticalExtrema

/-! Actual Spin(9) support extrema on the compact round tangent sphere.
The two supporting round norms sandwich the given metric everywhere. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators
open Set Filter Topology

theorem spin9SupportInv (F:SphereMetric Spin9Index) (hF:Spin9StandardInvariant F)
    {A:Matrix Spin9Index Spin9Index ℝ} (hA:Spin9Generated A) (x p:Vec Spin9Index) (hx:OnSphere x):
    support F.F (A.mulVec x) (A.mulVec p)=support F.F x p :=
  supportInvariantUnderPairingMap F A.mulVec
    (fun y=>⟨A.transpose.mulVec y,by rw [Matrix.mulVec_mulVec,spin9Generated_orthogonal_right hA,Matrix.one_mulVec]⟩)
    (spin9Generated_pairing hA) (fun x y hx hy=>spin9Generated_metric F hF hA x y hx hy) x p hx

theorem spin9_support_base_extrema (F:SphereMetric Spin9Index):
    ∃ a b:Vec Spin9Index,Tangent spin9Base a ∧ dot a a=1 ∧ Tangent spin9Base b ∧ dot b b=1 ∧
      ∀ p,Tangent spin9Base p→dot p p=1→
      support F.F spin9Base a≤support F.F spin9Base p ∧ support F.F spin9Base p≤support F.F spin9Base b:=by
  let S:=roundTangentSphere spin9Base
  have hS:S.Nonempty:=by
    refine ⟨spin9Join 0 spin9UpperBase,?_⟩
    change Tangent spin9Base (spin9Join 0 spin9UpperBase) ∧ dot (spin9Join 0 spin9UpperBase) (spin9Join 0 spin9UpperBase)=1
    constructor <;> norm_num [Tangent,spin9Base,spin9Join,spin9UpperBase,dot,Fintype.sum_prod_type,Fin.sum_univ_succ]
  have hc:ContinuousOn (support F.F spin9Base) S:=by
    intro p hp
    change Tangent spin9Base p ∧ dot p p=1 at hp
    have hn:p≠0:=by intro h;rw [h] at hp;norm_num [dot] at hp
    exact (actualAmbientSupportSmooth F spin9Base p spin9_base_unit hp.1 hn).continuousAt.continuousWithinAt
  obtain ⟨a,ha,hmin⟩:=(roundTangentSphereCompact spin9Base).exists_isMinOn hS hc
  obtain ⟨b,hb,hmax⟩:=(roundTangentSphereCompact spin9Base).exists_isMaxOn hS hc
  change Tangent spin9Base a ∧ dot a a=1 at ha
  change Tangent spin9Base b ∧ dot b b=1 at hb
  exact ⟨a,b,ha.1,ha.2,hb.1,hb.2,fun p hp hpu=>⟨hmin ⟨hp,hpu⟩,hmax ⟨hp,hpu⟩⟩⟩

theorem spin9_support_extrema_global (F:SphereMetric Spin9Index) (hF:Spin9StandardInvariant F)
    (a b:Vec Spin9Index)
    (hbound:∀ p,Tangent spin9Base p→dot p p=1→
      support F.F spin9Base a≤support F.F spin9Base p ∧ support F.F spin9Base p≤support F.F spin9Base b)
    (x p:Vec Spin9Index) (hx:OnSphere x) (hp:Tangent x p) (hpn:p≠0):
    support F.F spin9Base a*roundLength p≤support F.F x p ∧
      support F.F x p≤support F.F spin9Base b*roundLength p:=by
  obtain ⟨A,hA,hAx⟩:=spin9_generated_transitive_base x hx
  let r:=roundLength p
  have hr:0<r:=roundLengthPositive p hpn
  let u:=r⁻¹ • A.transpose.mulVec p
  have hU:Tangent spin9Base u:=by
    unfold u
    apply tangentScaled
    unfold Tangent
    rw [←sphereMatrix_dot_transpose,hAx]
    exact hp
  have hU1:dot u u=1:=by
    unfold u
    rw [dotSmulLeft,dotSmulRight,spin9Generated_pairing (spin9Generated_transpose hA),←actualRoundLengthSquare]
    change r⁻¹*(r⁻¹*r^2)=1
    field_simp [hr.ne']
  have hun:u≠0:=by intro h;rw [h] at hU1;norm_num [dot] at hU1
  have hAu:A.mulVec (r • u)=p:=by
    unfold u
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,Matrix.mulVec_mulVec,spin9Generated_orthogonal_right hA,Matrix.one_mulVec]
  have he:=spin9SupportInv F hF hA spin9Base (r • u) spin9_base_unit
  rw [hAx,hAu,supportHomogeneousPositive F spin9Base u r hr spin9_base_unit hU hun] at he
  obtain ⟨hl,hh⟩:=hbound u hU hU1
  rw [he]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hl hr.le,mul_le_mul_of_nonneg_right hh hr.le]

theorem spin9_support_lower_primal_upper (F:SphereMetric Spin9Index) (l:ℝ) (hl:0<l)
    (h:∀ x p,OnSphere x→Tangent x p→p≠0→l*roundLength p≤support F.F x p)
    (x y:Vec Spin9Index) (hx:OnSphere x) (hy:Tangent x y):
    F.F x y≤roundLength y/l:=by
  by_cases hyn:y=0
  · subst y;rw [F.zero x hx];simp [roundLength,dot]
  let a:=F.F x y
  have ha:0<a:=F.positive x y hx hy hyn
  let u:=a⁻¹ • y
  have hu:Tangent x u:=tangentScaled x y _ hy
  have hu1:F.F x u=1:=by unfold u;rw [F.posHomogeneous x y _ hx hy (inv_pos.mpr ha),inv_mul_cancel₀ ha.ne']
  let p:=primalMomentum F x u
  obtain ⟨hp,hp1,hpu⟩:=actualUnitMomentumLegendre F x u hx hu hu1
  have hpn:p≠0:=actualUnitMomentumNonzero F x u hx hu hu1
  have hL:=h x p hx hp hpn
  change support F.F x p=1 at hp1
  rw [hp1] at hL
  have hq:dot p y=a:=by
    change dot p (a⁻¹ • y)=1 at hpu
    rw [dotSmulRight,←div_eq_inv_mul] at hpu
    exact (div_eq_iff ha.ne').mp hpu |>.trans (one_mul a)
  have hc:=actualRoundCauchySchwarz p y
  rw [hq] at hc
  apply (le_div_iff₀ hl).mpr
  change a*l≤roundLength y
  nlinarith [mul_le_mul_of_nonneg_right hL (show 0 ≤ roundLength y from Real.sqrt_nonneg (dot y y)),mul_le_mul_of_nonneg_right hc hl.le]

theorem spin9_support_upper_primal_lower (F:SphereMetric Spin9Index) (l:ℝ) (hl:0<l)
    (h:∀ x p,OnSphere x→Tangent x p→p≠0→support F.F x p≤l*roundLength p)
    (x y:Vec Spin9Index) (hx:OnSphere x) (hy:Tangent x y):
    roundLength y/l≤F.F x y:=by
  by_cases hyn:y=0
  · subst y;rw [F.zero x hx];simp [roundLength,dot]
  have ha:=F.positive x y hx hy hyn
  have hr:=roundLengthPositive y hyn
  have hb:=primalSupportPairingBound F x y y hx hy hyn hy
  have hc:=mul_le_mul_of_nonneg_right (h x y hx hy hyn) ha.le
  have hh:=hb.trans hc
  rw [←actualRoundLengthSquare] at hh
  have hD:roundLength y≤l*F.F x y:=by
    apply (le_of_mul_le_mul_left _ hr)
    nlinarith
  exact (div_le_iff₀ hl).mpr (by simpa [mul_comm] using hD)

theorem spin9_extremal_primal_unit (F:SphereMetric Spin9Index) (l:ℝ) (hl:0<l)
    (x n:Vec Spin9Index) (hx:OnSphere x) (hn:Tangent x n) (hnu:dot n n=1)
    (hs:support F.F x n=l)
    (h:(∀ y,Tangent x y→F.F x y≤roundLength y/l)∨
       (∀ y,Tangent x y→ roundLength y/l≤F.F x y)):
    F.F x (l • n)=1:=by
  have hnn:n≠0:=by intro h;rw [h] at hnu;norm_num [dot] at hnu
  have hR:roundLength n=1:=by simp [roundLength,hnu]
  have hTan:=tangentScaled x n l hn
  have hLen:roundLength (l • n)=l:=by rw [actualRoundLengthPositiveScale n l hl.le,hR,mul_one]
  rcases h with h|h
  · apply le_antisymm
    · have H:=h (l • n) hTan
      rwa [hLen,div_self hl.ne'] at H
    · have H:=primalSupportPairingBound F x n (l • n) hx hn hnn hTan
      rw [dotSmulRight,hnu,mul_one,hs] at H
      nlinarith
  · obtain ⟨y,hy,hy1,hym⟩:=actualSupportMax F x n hx hn hnn
    rw [hs] at hym
    have hyR:=h y hy
    rw [hy1] at hyR
    have hu:roundLength y≤l:=(div_le_iff₀ hl).mp hyR |>.trans (by simp)
    have hc:=actualRoundCauchySchwarz n y
    rw [hym,hR,one_mul] at hc
    have hR2:roundLength y=l:=le_antisymm hu hc
    have hzero:dot (y-l • n) (y-l • n)=0:=by
      rw [dotSubLeft,dotSubRight,dotSubRight,dotSmulLeft,dotSmulRight,dotSmulRight,dotSmulLeft,dotSwapActual y n,hym,hnu,←actualRoundLengthSquare,hR2]
      ring
    have he:y=l • n:=by
      by_contra hne
      exact (ne_of_gt (roundDotSelfPositive (y-l • n) (sub_ne_zero.mpr hne))) hzero
    rwa [he] at hy1

end
end HomogeneousRanders
