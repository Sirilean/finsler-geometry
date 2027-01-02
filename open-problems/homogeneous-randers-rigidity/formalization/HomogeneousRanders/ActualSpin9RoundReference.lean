import HomogeneousRanders.ActualSpin9ComparisonGeodesic

/-! The actual scaled round reference geodesics are relabelled
orthogonal round geodesics, not a new geodesic hypothesis. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Set Filter Topology

def spin9IndexEquiv:Spin9Index≃Fin 16:=Fintype.equivFinOfCardEq (by decide)

def spin9RoundMetric:SphereMetric Spin9Index :=
  actualReindexedMetric (actualRoundSphereMetric 16) spin9IndexEquiv.symm

theorem spin9RoundMetric_norm (x y:Vec Spin9Index):spin9RoundMetric.F x y=roundLength y:=by
  change roundLength ((actualVecReindex spin9IndexEquiv.symm).symm y)=roundLength y
  rw [actualVecReindexSymm,ContinuousLinearEquiv.symm_symm]
  unfold roundLength;rw [actualVecReindexDot]

def spin9ReferenceMetric (l:ℝ) (hl:0<l):SphereMetric Spin9Index:=
  actualScaledSphereMetric spin9RoundMetric l⁻¹ (inv_pos.mpr hl)

theorem spin9ReferenceMetric_norm (l:ℝ) (hl:0<l) (x y:Vec Spin9Index):
    (spin9ReferenceMetric l hl).F x y=roundLength y/l:=by
  change l⁻¹*spin9RoundMetric.F x y=_
  rw [spin9RoundMetric_norm,div_eq_mul_inv,mul_comm]

theorem spin9_actual_round_geodesic (hAtlas:HasAtlas (ι:=Spin9Index) 15)
    (x n:Vec Spin9Index) (hx:OnSphere x) (hn:Tangent x n) (hnu:dot n n=1):
    UnitGeodesic 15 spin9RoundMetric (fun t=>Real.cos t • x+Real.sin t • n):=by
  let A:=actualVecReindex spin9IndexEquiv
  have hAx:OnSphere (A x):=by unfold OnSphere;rw [actualVecReindexDot];exact hx
  have hAn:Tangent (A x) (A n):=by unfold Tangent;rw [actualVecReindexDot];exact hn
  have hAn1:(actualRoundSphereMetric 16).F (A x) (A n)=1:=by
    change Real.sqrt (dot (A n) (A n))=1
    rw [actualVecReindexDot,hnu,Real.sqrt_one]
  have hAtlas':=actualReindexAtlas spin9IndexEquiv hAtlas
  obtain ⟨γ,hγ,hγ0,hγd⟩:=actualGlobalUnitGeodesic (actualRoundSphereMetric 16) hAtlas' (A x) (A n) hAx hAn hAn1
  have hf:=actualRoundGeodesicFormula hAtlas' γ hγ
  have hG:=actualReindexUnitGeodesic (actualRoundSphereMetric 16) spin9IndexEquiv.symm γ hγ
  have he:(actualVecReindex spin9IndexEquiv.symm ∘ γ)=(fun t=>Real.cos t • x+Real.sin t • n):=by
    funext t
    change actualVecReindex spin9IndexEquiv.symm (γ t)=_
    rw [hf t,hγ0,hγd,map_add,map_smul,map_smul,actualVecReindexSymm]
    change Real.cos t • (A.symm (A x))+Real.sin t • (A.symm (A n))=_
    rw [A.symm_apply_apply,A.symm_apply_apply]
  rwa [he] at hG

theorem spin9_actual_reference_geodesic (hAtlas:HasAtlas (ι:=Spin9Index) 15)
    (l:ℝ) (hl:0<l) (x n:Vec Spin9Index) (hx:OnSphere x) (hn:Tangent x n) (hnu:dot n n=1):
    UnitGeodesic 15 (spin9ReferenceMetric l hl) (fun t=>Real.cos (l*t) • x+Real.sin (l*t) • n):=by
  have h:=actualUnitGeodesicMetricTimeScale spin9RoundMetric l⁻¹ (inv_pos.mpr hl) _
    (spin9_actual_round_geodesic hAtlas x n hx hn hnu)
  simpa [spin9ReferenceMetric,inv_inv] using h

theorem spin9_reference_velocity (l:ℝ) (x n:Vec Spin9Index) (t:ℝ):
    deriv (fun t=>Real.cos (l*t) • x+Real.sin (l*t) • n) t=
      l • ((-Real.sin (l*t)) • x+Real.cos (l*t) • n):=by
  have hc:HasDerivAt (fun t:ℝ=>l*t) l t:=by simpa using (hasDerivAt_id t).const_mul l
  have H:=(((Real.hasDerivAt_cos (l*t)).comp t hc).smul (hasDerivAt_const t x)).add
    (((Real.hasDerivAt_sin (l*t)).comp t hc).smul (hasDerivAt_const t n))
  refine H.deriv.trans ?_
  simp only [smul_add,smul_smul,smul_zero,zero_add]
  congr 1 <;> rw [mul_comm]

theorem spin9_extremal_actual_geodesic (F:SphereMetric Spin9Index) (hF:Spin9StandardInvariant F)
    (hAtlas:HasAtlas (ι:=Spin9Index) 15)
    (l:ℝ) (hl:0<l) (x n:Vec Spin9Index) (hx:OnSphere x) (hn:Tangent x n) (hnu:dot n n=1)
    (hs:support F.F x n=l)
    (h:(∀ x y,OnSphere x→Tangent x y→F.F x y≤roundLength y/l)∨
       (∀ x y,OnSphere x→Tangent x y→ roundLength y/l≤F.F x y)):
    UnitGeodesic 15 F (fun t=>Real.cos (l*t) • x+Real.sin (l*t) • n):=by
  let G:=spin9ReferenceMetric l hl
  let γ:=fun t=>Real.cos (l*t) • x+Real.sin (l*t) • n
  have hG:=spin9_actual_reference_geodesic hAtlas l hl x n hx hn hnu
  have hbound:(∀ x y,OnSphere x→Tangent x y→F.F x y≤G.F x y)∨
      (∀ x y,OnSphere x→Tangent x y→G.F x y≤F.F x y):=by
    rcases h with h|h
    · left;intro a b ha hb;unfold G;rw [spin9ReferenceMetric_norm];exact h a b ha hb
    · right;intro a b ha hb;unfold G;rw [spin9ReferenceMetric_norm];exact h a b ha hb
  apply spin9_bounding_metric_geodesic F G hbound γ hG
  intro t
  obtain ⟨A,hA,hAx,hAn⟩:=spin9_greatcircle_group_orbit x n hx hn hnu (l*t)
  have hu:=spin9_extremal_primal_unit F l hl x n hx hn hnu hs
    (by rcases h with h|h;exact Or.inl (fun y hy=>h x y hx hy);exact Or.inr (fun y hy=>h x y hx hy))
  have hvel:=spin9_reference_velocity l x n t
  change F.F (γ t) (deriv γ t)=1
  unfold γ;rw [hvel]
  have he:=spin9Generated_metric F hF hA x (l • n) hx (tangentScaled x n l hn)
  rw [hAx,Matrix.mulVec_smul,hAn,hu] at he
  exact he

end
end HomogeneousRanders
