import HomogeneousRanders.ActualSphereActionSmoothRadialCoordinates

/-! Smooth realization of every limit isometry jet field under
the true uniform short nonconjugacy property (proved for the
constant-flag and homogeneous scalar-flag settings). The radial
coordinate inverse is at a nonzero tangent vector, so the
nonsmooth zero section of a Finsler spray is never differentiated.
A radial extension with a scalar bump supplies an actual smooth
ambient representative of the sphere restriction. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Set Filter Topology

def sphereJetPoint {n:ℕ} {F:SphereMetric (Fin (n+1))}
    (J:SphereJetField n) (hJ:J∈actualIsometryJetClosure F) (x:RoundSphereType n):RoundSphereType n:=
  ⟨sphereJetValue J x,actualIsometryJetClosure_onSphere J hJ x⟩

def sphereJetTangentMap {n:ℕ} {F:SphereMetric (Fin (n+1))}
    (J:SphereJetField n) (hJ:J∈actualIsometryJetClosure F) (x:RoundSphereType n):
    collapseTangentSubmodule x.val→L[ℝ]collapseTangentSubmodule (sphereJetPoint J hJ x).val:=
  ({toFun:=fun v=>⟨sphereJetLinear J x v.val,(actualIsometryJetClosure_preservesGauge J hJ x v.val v.property).1⟩
    map_add':=by intro a b;apply Subtype.ext;exact map_add _ _ _
    map_smul':=by intro r a;apply Subtype.ext;exact map_smul _ _ _}:
    collapseTangentSubmodule x.val→ₗ[ℝ]collapseTangentSubmodule (sphereJetPoint J hJ x).val).toContinuousLinearMap

theorem sphereJetTangentMap_nonzero {n:ℕ} {F:SphereMetric (Fin (n+1))}
    (J:SphereJetField n) (hJ:J∈actualIsometryJetClosure F) (x:RoundSphereType n)
    (v:collapseTangentSubmodule x.val) (hv:v.val≠0):
    (sphereJetTangentMap J hJ x v).val≠0:=by
  intro h
  have H:0<F.F x.val v.val:=F.positive _ _ x.property v.property hv
  have he: F.F (sphereJetPoint J hJ x).val (sphereJetTangentMap J hJ x v).val=F.F x.val v.val:=
    (actualIsometryJetClosure_preservesGauge J hJ x v.val v.property).2
  rw [h,F.zero _ (sphereJetPoint J hJ x).property] at he
  linarith

theorem sphereJetRadialEquivariance {n:ℕ} {F:SphereMetric (Fin (n+1))}
    {hAtlas:HasAtlas (ι:=Fin (n+1)) n} (P:ActualUnitFlowFamily F hAtlas)
    (J:SphereJetField n) (hJ:J∈actualIsometryJetClosure F) (x:RoundSphereType n)
    (v:collapseTangentSubmodule x.val):
    sphereJetPoint J hJ (actualRadialExp P x.val x.property v)=
      actualRadialExp P (sphereJetPoint J hJ x).val (sphereJetPoint J hJ x).property
        (sphereJetTangentMap J hJ x v):=by
  let y:=sphereJetPoint J hJ x
  let w:=sphereJetTangentMap J hJ x v
  by_cases hv:v.val=0
  · have hw:w.val=0:=by change sphereJetLinear J x v.val=0;rw [hv,map_zero]
    unfold actualRadialExp
    rw [actualBoundaryRadialFlowEndpointZero F x.val x.property 1 P.flow P.unitInvariant v hv,
      actualBoundaryRadialFlowEndpointZero F y.val y.property 1 P.flow P.unitInvariant w hw]

  · have hr:0<F.F x.val v.val:=F.positive _ _ x.property v.property hv
    let r:=F.F x.val v.val
    have hwr:F.F y.val w.val=r:=(actualIsometryJetClosure_preservesGauge J hJ x v.val v.property).2
    let u:=r⁻¹ • v.val
    have hu:Tangent x.val u:=tangentScaled x.val v.val _ v.property
    have hu1:F.F x.val u=1:=by unfold u;rw [F.posHomogeneous _ _ _ x.property v.property (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']
    have he:=actualIsometryJetClosure_flowEquivariance P J hJ x u hu hu1 r
    apply Subtype.ext
    unfold actualRadialExp
    rw [actualBoundaryRadialFlowEndpointPositive F y.val y.property 1 P.flow P.unitInvariant w (by rwa [hwr]),one_mul]
    simp only [boundaryNormalize,hwr]
    have hval:actualBoundaryRadialFlowEndpoint F x.val x.property 1 P.flow P.unitInvariant v=
      ⟨(P.flow (x.val,u) r).1,(P.unitInvariant _ ⟨x.property,hu,hu1⟩ r).1⟩:=by
      apply Subtype.ext
      rw [actualBoundaryRadialFlowEndpointPositive F x.val x.property 1 P.flow P.unitInvariant v hr,one_mul]
      rfl
    change sphereJetValue J (actualBoundaryRadialFlowEndpoint F x.val x.property 1 P.flow P.unitInvariant v)=
      (P.flow (y.val,r⁻¹ • w.val) r).1
    rw [hval]
    have hh:sphereJetLinear J x u=r⁻¹ • w.val:=by unfold u;rw [map_smul];rfl
    rwa [hh] at he

def sphereNormalizePoint {n:ℕ} (p:Vec (Fin (n+1))) (hp:p≠0):RoundSphereType n:=
  ⟨(roundLength p)⁻¹ • p,normalizedRoundDirection p hp⟩

theorem sphereNormalizePoint_onSphere {n:ℕ} (p:RoundSphereType n):
    sphereNormalizePoint p.val (by intro h;have H:=p.property;rw [h] at H;norm_num [OnSphere,dot] at H)=p:=by
  apply Subtype.ext
  have h:roundLength p.val=1:=by unfold roundLength;rw [show dot p.val p.val=1 from p.property];norm_num
  simp [sphereNormalizePoint,h]

def sphereJetNormalizationFunction {n:ℕ} {F:SphereMetric (Fin (n+1))}
    (J:SphereJetField n) (hJ:J∈actualIsometryJetClosure F) (p:Vec (Fin (n+1))):Vec (Fin (n+1)):=
  if hp:p=0 then 0 else (sphereJetPoint J hJ (sphereNormalizePoint p hp)).val

theorem sphereJetNormalizationFunction_smoothAt {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F)
    (J:SphereJetField n) (hJ:J∈actualIsometryJetClosure F)
    (p:Vec (Fin (n+1))) (hp:p≠0):
    ContDiffAt ℝ ∞ (sphereJetNormalizationFunction J hJ) p:=by
  let y:=sphereNormalizePoint p hp
  obtain ⟨x,v,hv,hy,hNC⟩:=actualSphereActionNonzeroRadialCenter hn P hShort y
  have hex : ∃ g:collapseTangentSubmodule y.val→collapseTangentSubmodule x.val,
      ContDiffAt ℝ ∞ g 0 ∧ g 0=v ∧
      ∀ᶠ z in nhds y,actualRadialExp P x.val x.property (g (actualBoundaryProjection y.val y.property z.val))=z := by
    rw [←hy]
    exact actualSphereActionProjectedRadialLocalInverse P x v hv hNC
  obtain ⟨g,hg,hg0,hginv⟩ := hex

  let Q:=actualBoundaryProjection y.val y.property
  let Y:=fun z:Vec (Fin (n+1))=>(roundLength z)⁻¹ • z
  have hY:ContDiffAt ℝ ∞ Y p:=by
    have hL:ContDiffAt ℝ ∞ roundLength p:=by
      unfold roundLength
      exact (show ContDiff ℝ ∞ (fun z:Vec (Fin (n+1))=>dot z z) by unfold dot;fun_prop).contDiffAt.sqrt
        (roundDotSelfPositive _ hp).ne'
    exact (hL.inv (roundLengthPositive _ hp).ne').smul contDiffAt_id
  have hQ0:Q (Y p)=0:=actualBoundaryProjectionBaseZero y.val y.property
  have hQV:ContDiffAt ℝ ∞ (fun z=>g (Q (Y z))) p:=by
    have H:=Q.contDiff.contDiffAt.comp p hY
    rw [←hQ0] at hg
    exact hg.comp p H
  let a:=sphereJetPoint J hJ x
  let L:=sphereJetTangentMap J hJ x
  have hgv:g (Q (Y p))=v:=by rw [hQ0,hg0]
  have hLv:(L v).val≠0:=sphereJetTangentMap_nonzero J hJ x v hv
  have hR:=actualSphereActionRadialSmooth P a.val a.property (L v) hLv
  have hS:ContDiffAt ℝ ∞ (fun z=>(actualRadialExp P a.val a.property (L (g (Q (Y z))))).val) p:=by
    rw [←hgv] at hR
    exact hR.comp (f:=fun z=>L (g (Q (Y z)))) p (L.contDiff.contDiffAt.comp p hQV)
  have hN:∀ᶠ z in nhds p,z≠0:=isOpen_compl_singleton.mem_nhds hp
  let N:Vec (Fin (n+1))→RoundSphereType n:=fun z=>if hz:z=0 then y else sphereNormalizePoint z hz
  have hNY:(fun z=>(N z).val)=ᶠ[nhds p]Y:=by
    filter_upwards [hN] with z hz
    simp [N,hz,Y,sphereNormalizePoint]
  have hNc:ContinuousAt N p:=by
    apply tendsto_subtype_rng.mpr
    exact hY.continuousAt.congr_of_eventuallyEq hNY
  have hNp:N p=y:=by simp [N,hp,y]
  have hZ:∀ᶠ z in nhds p,actualRadialExp P x.val x.property (g (Q (N z).val))=N z:=
    hNc.eventually (show ∀ᶠ w in 𝓝 (N p),actualRadialExp P x.val x.property (g (Q w.val))=w by rw [hNp];exact hginv)
  apply hS.congr_of_eventuallyEq
  filter_upwards [hN,hZ,hNY] with z hz hzinv hzy
  have he:actualRadialExp P x.val x.property (g (Q (Y z)))=sphereNormalizePoint z hz:=by
    rw [←hzy]
    simpa [N,hz] using hzinv
  have H:=sphereJetRadialEquivariance P J hJ x (g (Q (Y z)))
  rw [he] at H
  unfold sphereJetNormalizationFunction
  rw [dif_neg hz]
  exact (congrArg Subtype.val H)

end
end HomogeneousRanders
