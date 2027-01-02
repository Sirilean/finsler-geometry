import HomogeneousRanders.ActualSphereActionSO
import HomogeneousRanders.ActualQuaternionicConstantRigidity
import HomogeneousRanders.ActualNavigationCurvatureConverse

/-! Generic proof for a genuine standard matrix action with transitive
isotropy. The action's own geometric transitivity is explicitly an
interface, not the desired Finsler conclusion. For SO the concrete
frame proof above supplies it; the exceptional G2/Spin7 and complete
compact-Lie action classification remain separately identified. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped BigOperators ContDiff

def ActualRoundIsotropyAction {m:ℕ} (G:Matrix (Fin m) (Fin m) ℝ→Prop):Prop:=
  (∀ A,G A→RealPairingMatrix A) ∧
  (∀ x z,OnSphere x→OnSphere z→∃ A,G A ∧ A.mulVec x=z) ∧
  (∀ x y z,OnSphere x→OnSphere y→OnSphere z→Tangent x y→Tangent x z→
    ∃ A,G A ∧ A.mulVec x=x ∧ A.mulVec y=z)

def ActualRoundActionInvariant {m:ℕ} (G:Matrix (Fin m) (Fin m) ℝ→Prop)
    (F:SphereMetric (Fin m)):Prop:=
  ∀ A,G A→∀ x y,OnSphere x→Tangent x y→F.F (A.mulVec x) (A.mulVec y)=F.F x y

theorem actualIsotropyInvariantRoundNorm {m:ℕ} (G:Matrix (Fin m) (Fin m) ℝ→Prop)
    (hG:ActualRoundIsotropyAction G) (F:SphereMetric (Fin m)) (hF:ActualRoundActionInvariant G F)
    (x n:Vec (Fin m)) (hx:OnSphere x) (hn:OnSphere n) (ht:Tangent x n):
    ∃ c>0,∀ z w,OnSphere z→Tangent z w→F.F z w=c*roundLength w:=by
  let c:=F.F x n
  have hnn:n≠0:=by intro h;rw [h] at hn;norm_num [OnSphere,dot] at hn
  have hc:0<c:=F.positive x n hx ht hnn
  refine ⟨c,hc,?_⟩
  intro z w hz hw
  by_cases h0:w=0
  · subst w;rw [F.zero z hz];simp [roundLength,dot]
  let r:=roundLength w
  have hr:0<r:=roundLengthPositive w h0
  let u:=r⁻¹ • w
  have hU:Tangent z u:=tangentScaled z w _ hw
  have hU1:OnSphere u:=by
    unfold OnSphere u
    rw [dotSmulLeft,dotSmulRight,←actualRoundLengthSquare]
    change r⁻¹*(r⁻¹*r^2)=1
    field_simp [hr.ne']
  obtain ⟨A,hA,hAx⟩:=hG.2.1 x z hx hz
  have hAn:OnSphere (A.mulVec n):=by unfold OnSphere;rw [(hG.1 A hA).2];exact hn
  have hAt:Tangent z (A.mulVec n):=by unfold Tangent;rw [←hAx,(hG.1 A hA).2];exact ht
  obtain ⟨B,hB,hBz,hBn⟩:=hG.2.2 z (A.mulVec n) u hz hAn hU1 hAt hU
  have ha:=hF A hA x n hx ht
  rw [hAx] at ha
  have hb:=hF B hB z (A.mulVec n) hz hAt
  rw [hBz,hBn,ha] at hb
  have hW:r • u=w:=by unfold u;rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  rw [←hW,F.posHomogeneous z u r hz hU hr,hb,hW]
  change r*c=c*r
  ring

theorem actualRoundNorm_support {m:ℕ} (F:SphereMetric (Fin m)) (c:ℝ) (hc:0<c)
    (h:∀ x y,OnSphere x→Tangent x y→F.F x y=c*roundLength y)
    (x p:Vec (Fin m)) (hx:OnSphere x) (hp:Tangent x p):
    support F.F x p=c⁻¹*roundLength p:=by
  let G:=actualScaledSphereMetric (actualRoundSphereMetric m) c hc
  have he:support F.F x p=support G.F x p:=by
    unfold support
    apply congrArg sSup
    ext a
    constructor <;> rintro ⟨y,hy,h1,rfl⟩ <;> refine ⟨y,hy,?_,rfl⟩
    · change c*roundLength y≤1
      rwa [h x y hx hy] at h1
    · rw [h x y hx hy]
      exact h1
  rw [he,actualSupportMetricScale (actualRoundSphereMetric m) c hc x p hx hp,actualRoundSupport x p hx hp]

theorem actualRoundSupport_constantFlag {m d:ℕ} (F:SphereMetric (Fin m)) (s:ℝ) (hs:0<s)
    (hAtlas:HasAtlas (ι:=Fin m) d)
    (h:∀ x p,OnSphere x→Tangent x p→support F.F x p=s*roundLength p):
    ConstantFlag d F (s^2):=by
  let G:=actualScaledSphereMetric F s hs
  have hNav:NavigationSupport G.F (0:Matrix (Fin m) (Fin m) ℝ):=by
    intro x p hx hp
    change support (actualScaledSphereMetric F s hs).F x p=roundLength p+dot p (ambientAct (0:Matrix (Fin m) (Fin m) ℝ) x)
    rw [actualSupportMetricScale F s hs x p hx hp,h x p hx hp,←mul_assoc,inv_mul_cancel₀ hs.ne',one_mul]
    simp [ambientAct,dot]
  have hK:=actualNavigationConverseConstantFlag G (0:Matrix (Fin m) (Fin m) ℝ) 0
    (by simp [Skew]) (by simp [ConstantLength]) hNav hAtlas
  simpa using (actualConstantFlagMetricScaleIff d F s hs 1).mp hK

theorem actualRoundIsotropy_scalarFlag {m d:ℕ} (G:Matrix (Fin m) (Fin m) ℝ→Prop)
    (hG:ActualRoundIsotropyAction G) (F:SphereMetric (Fin m)) (hF:ActualRoundActionInvariant G F)
    (hAtlas:HasAtlas (ι:=Fin m) d)
    (x n:Vec (Fin m)) (hx:OnSphere x) (hn:OnSphere n) (ht:Tangent x n):
    ∃ s>0,(∀ x p,OnSphere x→Tangent x p→support F.F x p=s*roundLength p) ∧ ConstantFlag d F (s^2):=by
  obtain ⟨c,hc,h⟩:=actualIsotropyInvariantRoundNorm G hG F hF x n hx hn ht
  have hS:=actualRoundNorm_support F c hc h
  exact ⟨c⁻¹,inv_pos.mpr hc,hS,actualRoundSupport_constantFlag F c⁻¹ (inv_pos.mpr hc) hAtlas hS⟩

theorem actualRoundIsotropy_constantFlag {m d:ℕ} (hd:2≤d)
    (G:Matrix (Fin m) (Fin m) ℝ→Prop)
    (hG:ActualRoundIsotropyAction G) (F:SphereMetric (Fin m)) (hF:ActualRoundActionInvariant G F)
    (hK:ConstantFlag d F 1)
    (x n:Vec (Fin m)) (hx:OnSphere x) (hn:OnSphere n) (ht:Tangent x n):
    ∀ x p,OnSphere x→Tangent x p→support F.F x p=roundLength p:=by
  obtain ⟨s,hs,hS,hKs⟩:=actualRoundIsotropy_scalarFlag G hG F hF hK.1 x n hx hn ht
  obtain ⟨C,q,hq,_⟩:=hK.1 x hx
  let i:Fin d:=⟨0,by omega⟩
  let v:=localBasis i
  have hv:v≠0:=by
    intro H
    have h:=congrFun H i
    simp [v,localBasis] at h
  let L:=chartEnergy F C
  obtain ⟨u,hu,hnu⟩:=positiveNormalExists hd (gMatrix L q v) v hv
    (fun a ha=>actualChartMatrixPositive F C q v a hq hv ha)
  have hU:=actualChartMatrixPositive F C q v u hq hv hu
  have hV:=F.positive _ _ (C.sphereImage q hq) (C.tangentImage q hq v) (chartTangentNonzero C q v hq hv)
  have hL:0<2*L q v:=by
    unfold L chartEnergy energy
    positivity
  have h1:=hK.2 C q v hq hv u hnu
  have h2:=hKs.2 C q v hq hv u hnu
  have hprod:0<(2*L q v)*bilinear (gMatrix L q v) u u:=mul_pos hL hU
  have he:s^2=1:=by
    have H: (s^2-1)*((2*L q v)*bilinear (gMatrix L q v) u u)=0:=by
      change _=1*(2*L q v)*bilinear (gMatrix L q v) u u at h1
      change _=s^2*(2*L q v)*bilinear (gMatrix L q v) u u at h2
      nlinarith [h1.symm.trans h2]
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right hprod.ne')
  have hs1:s=1:=by nlinarith
  intro x p hx hp
  rw [hS x p hx hp,hs1,one_mul]

theorem spin9_actual_constant_support (F:SphereMetric Spin9Index) (hF:Spin9StandardInvariant F)
    (hK:ConstantFlag 15 F 1):
    ∀ x p,OnSphere x→Tangent x p→support F.F x p=roundLength p:=by
  obtain ⟨z,hz,hzn,hEnd⟩:=actualConstantFirstTimeAnyIndex (by decide:1<15) spin9IndexEquiv F hK spin9Base spin9_base_unit
  exact spin9_actual_normalized_support F hF hK.1 z hz hzn (fun γ hγ h0=>(hEnd γ hγ h0).2)

theorem spin9_reindex_support (F:SphereMetric Spin9Index)
    (x p:Vec Spin9Index) (hx:OnSphere x):
    support (actualReindexedMetric F spin9IndexEquiv).F (actualVecReindex spin9IndexEquiv x)
      (actualVecReindex spin9IndexEquiv p)=support F.F x p:=by
  have _base := hx
  let A:=actualVecReindex spin9IndexEquiv
  unfold support
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨y,hy,h1,he⟩
    let w:=A.symm y
    have hW:A w=y:=A.apply_symm_apply _
    have ht:Tangent x w:=by unfold Tangent at *;rw [←actualVecReindexDot spin9IndexEquiv x w,hW];exact hy
    refine ⟨w,ht,?_,?_⟩
    · change F.F (A.symm (A x)) (A.symm y)≤1 at h1
      simpa [w] using h1
    · rw [←actualVecReindexDot spin9IndexEquiv p w,hW];exact he
  · rintro ⟨w,hw,h1,he⟩
    refine ⟨A w,?_,?_,?_⟩
    · unfold Tangent;rw [actualVecReindexDot];exact hw
    · change F.F (A.symm (A x)) (A.symm (A w))≤1
      rw [A.symm_apply_apply,A.symm_apply_apply];exact h1
    · rw [actualVecReindexDot];exact he

theorem spin9_actual_scalar_constant_flag (F:SphereMetric Spin9Index) (hF:Spin9StandardInvariant F)
    (hflag:ScalarFlag 15 F):
    ∃ s>0,(∀ x p,OnSphere x→Tangent x p→support F.F x p=s*roundLength p) ∧ ConstantFlag 15 F (s^2):=by
  obtain ⟨s,hs,hS⟩:=spin9_actual_scalar_support F hF hflag
  let G:=actualReindexedMetric F spin9IndexEquiv
  let A:=actualVecReindex spin9IndexEquiv
  have hSG:∀ x p,OnSphere x→Tangent x p→support G.F x p=s*roundLength p:=by
    intro x p hx hp
    have hX:OnSphere (A.symm x):=by unfold OnSphere;have H:=actualVecReindexDot spin9IndexEquiv (A.symm x) (A.symm x);rw [A.apply_symm_apply] at H;exact H.symm.trans hx
    have hP:Tangent (A.symm x) (A.symm p):=by unfold Tangent;have H:=actualVecReindexDot spin9IndexEquiv (A.symm x) (A.symm p);rw [A.apply_symm_apply,A.apply_symm_apply] at H;exact H.symm.trans hp
    have hLength:roundLength (A.symm p)=roundLength p:=by unfold roundLength;have H:=actualVecReindexDot spin9IndexEquiv (A.symm p) (A.symm p);rw [A.apply_symm_apply] at H;rw [←H]
    have H:=spin9_reindex_support F (A.symm x) (A.symm p) hX
    rw [A.apply_symm_apply,A.apply_symm_apply,hS _ _ hX hP,hLength] at H
    exact H
  have hKG:=actualRoundSupport_constantFlag G s hs (actualReindexAtlas spin9IndexEquiv hflag.1) hSG
  have hKF:=actualReindexConstantFlag G spin9IndexEquiv.symm (s^2) hKG
  rw [actualReindexedMetricInverse] at hKF
  exact ⟨s,hs,hS,hKF⟩

end
end HomogeneousRanders
