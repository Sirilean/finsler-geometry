import HomogeneousRanders.ActualSphereActionJetRealization

/-! The realized sphere map has a smooth ambient extension by
a radial cutoff. Its true tangential derivative equals the
actual limit jet, by differentiating genuine unit-geodesic
equivariance at time zero. It is a local smooth isometry. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Set Filter Topology

def sphereJetRadialCutoff:ContDiffBump (1:ℝ):=
  ⟨1/4,1/2,by norm_num,by norm_num⟩

def sphereJetAmbientMap {n:ℕ} {F:SphereMetric (Fin (n+1))}
    (J:SphereJetField n) (hJ:J∈actualIsometryJetClosure F) (p:Vec (Fin (n+1))):Vec (Fin (n+1)):=
  sphereJetRadialCutoff (dot p p) • sphereJetNormalizationFunction J hJ p

theorem sphereJetAmbientMap_onSphere {n:ℕ} {F:SphereMetric (Fin (n+1))}
    (J:SphereJetField n) (hJ:J∈actualIsometryJetClosure F) (x:RoundSphereType n):
    sphereJetAmbientMap J hJ x.val=sphereJetValue J x:=by
  have hx:x.val≠0:=by intro h;have H:=x.property;rw [h] at H;norm_num [OnSphere,dot] at H
  have h1:sphereJetRadialCutoff 1=1:=sphereJetRadialCutoff.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [sphereJetRadialCutoff]))
  unfold sphereJetAmbientMap sphereJetNormalizationFunction
  rw [show dot x.val x.val=1 from x.property,h1,dif_neg hx,one_smul,sphereNormalizePoint_onSphere]
  rfl

theorem sphereJetAmbientMap_smooth {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F)
    (J:SphereJetField n) (hJ:J∈actualIsometryJetClosure F):
    ContDiff ℝ ∞ (sphereJetAmbientMap J hJ):=by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp:p=0
  · subst p
    have hC:ContinuousAt (fun p:Vec (Fin (n+1))=>dot p p) 0:=selfDotContinuous.continuousAt
    have hsmall:∀ᶠ p:Vec (Fin (n+1)) in nhds 0,dot p p<(1:ℝ)/2:=by
      exact hC.eventually (gt_mem_nhds (show dot (0:Vec (Fin (n+1))) 0<1/2 by norm_num [dot]))
    have he:sphereJetAmbientMap J hJ=ᶠ[nhds 0](fun _=>0):=by
      filter_upwards [hsmall] with p h
      have hnot:dot p p∉Function.support sphereJetRadialCutoff:=by
        rw [sphereJetRadialCutoff.support_eq]
        intro H
        have H':|dot p p-1|<1/2:=by rw [←Real.dist_eq];exact Metric.mem_ball.mp H
        rw [abs_lt] at H'
        linarith
      have hb : sphereJetRadialCutoff (dot p p)=0 := by by_contra hh;exact hnot hh
      simp [sphereJetAmbientMap,hb]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · unfold sphereJetAmbientMap
    have hDot:ContDiff ℝ ∞ (fun p:Vec (Fin (n+1))=>dot p p):=by unfold dot;fun_prop
    exact (sphereJetRadialCutoff.contDiff.comp hDot).contDiffAt.smul
      (sphereJetNormalizationFunction_smoothAt hn P hShort J hJ p hp)

theorem sphereJetAmbientMap_derivative {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F)
    (J:SphereJetField n) (hJ:J∈actualIsometryJetClosure F)
    (x:RoundSphereType n) (v:Vec (Fin (n+1))) (hv:Tangent x.val v):
    fderiv ℝ (sphereJetAmbientMap J hJ) x.val v=sphereJetLinear J x v:=by
  by_cases h0:v=0
  · subst v;rw [map_zero,map_zero]
  let r:=F.F x.val v
  have hr:0<r:=F.positive _ _ x.property hv h0
  let u:=r⁻¹ • v
  have hu:Tangent x.val u:=tangentScaled x.val v _ hv
  have hu1:F.F x.val u=1:=by unfold u;rw [F.posHomogeneous _ _ _ x.property hv (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']
  have he:r • u=v:=by unfold u;rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  rw [←he,map_smul (fderiv ℝ (sphereJetAmbientMap J hJ) x.val) r u,map_smul (sphereJetLinear J x) r u]
  congr 1
  let γ:=fun t=>(P.flow (x.val,u) t).1
  have hγ:=P.geodesic (x.val,u) ⟨x.property,hu,hu1⟩
  have hγ0:γ 0=x.val:=congrArg Prod.fst (P.initial (x.val,u))
  have hγd:HasDerivAt γ u 0:=by
    have h:deriv γ 0=u:=(hγ.2 0).trans (congrArg Prod.snd (P.initial _))
    exact h ▸ (hγ.1.1.differentiable (by simp) 0).hasDerivAt
  have hF:=((sphereJetAmbientMap_smooth hn P hShort J hJ).differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγd
  rw [hγ0] at hF
  let q:=(sphereJetValue J x,sphereJetLinear J x u)
  have hq:q∈finslerUnitTangentLocus F:=actualIsometryJetClosure_preservesUnit J hJ x u hu hu1
  have hqγ:=P.geodesic q hq
  have hqD:HasDerivAt (fun t=>(P.flow q t).1) (sphereJetLinear J x u) 0:=by
    have h:deriv (fun t=>(P.flow q t).1) 0=q.2:=(hqγ.2 0).trans (congrArg Prod.snd (P.initial q))
    exact (hqγ.1.1.differentiable (by simp) 0).hasDerivAt.congr_deriv h
  have hEq:(fun t=>sphereJetAmbientMap J hJ (γ t))=(fun t=>(P.flow q t).1):=by
    funext t
    let z:RoundSphereType n:=⟨γ t,(hγ.1.2.1 t).1⟩
    change sphereJetAmbientMap J hJ z.val=(P.flow q t).1
    rw [sphereJetAmbientMap_onSphere J hJ z]
    exact actualIsometryJetClosure_flowEquivariance P J hJ x u hu hu1 t
  change HasDerivAt (fun t=>sphereJetAmbientMap J hJ (γ t)) _ 0 at hF
  rw [hEq] at hF
  exact hF.unique hqD

theorem sphereJetAmbientMap_preservesMetric {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F)
    (J:SphereJetField n) (hJ:J∈actualIsometryJetClosure F)
    (x v:Vec (Fin (n+1))) (hx:OnSphere x) (hv:Tangent x v):
    F.F (sphereJetAmbientMap J hJ x) (fderiv ℝ (sphereJetAmbientMap J hJ) x v)=F.F x v:=by
  let X:RoundSphereType n:=⟨x,hx⟩
  have H:=sphereJetAmbientMap_derivative hn P hShort J hJ X v hv
  have hX:=sphereJetAmbientMap_onSphere J hJ X
  rw [hX,H]
  exact (actualIsometryJetClosure_preservesGauge J hJ X v hv).2

end
end HomogeneousRanders
