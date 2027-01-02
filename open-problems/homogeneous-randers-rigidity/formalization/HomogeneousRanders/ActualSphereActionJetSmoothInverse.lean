import HomogeneousRanders.ActualSphereActionJetLocalHomeomorph

/-! Smooth inverse of the realized genuine isometry, obtained
in nonzero target exponential coordinates and the inverse
tangent map, with no differentiation at the zero section. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Set Filter Topology

def sphereJetPointEquiv {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas)
    (J:SphereJetField n) (hJ:J∈actualIsometryJetClosure F):
    RoundSphereType n≃RoundSphereType n:=
  Equiv.ofBijective (sphereJetPoint J hJ) (sphereJetPoint_bijective hn P J hJ)

def sphereJetInverseNormalization {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas)
    (J:SphereJetField n) (hJ:J∈actualIsometryJetClosure F)
    (p:Vec (Fin (n+1))):Vec (Fin (n+1)):=
  if hp:p=0 then 0 else ((sphereJetPointEquiv hn P J hJ).symm (sphereNormalizePoint p hp)).val

theorem sphereJetInverseNormalization_smoothAt {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F)
    (J:SphereJetField n) (hJ:J∈actualIsometryJetClosure F)
    (p:Vec (Fin (n+1))) (hp:p≠0):
    ContDiffAt ℝ ∞ (sphereJetInverseNormalization hn P J hJ) p:=by
  let y:=sphereNormalizePoint p hp
  obtain ⟨a,v,hv,hy,hNC⟩:=actualSphereActionNonzeroRadialCenter hn P hShort y
  have hex : ∃ g:collapseTangentSubmodule y.val→collapseTangentSubmodule a.val,
      ContDiffAt ℝ ∞ g 0 ∧ g 0=v ∧
      ∀ᶠ z in nhds y,actualRadialExp P a.val a.property (g (actualBoundaryProjection y.val y.property z.val))=z := by
    rw [←hy]
    exact actualSphereActionProjectedRadialLocalInverse P a v hv hNC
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
  let e:=sphereJetPointEquiv hn P J hJ
  let x:=e.symm a
  have hx:sphereJetPoint J hJ x=a:=e.apply_symm_apply a
  let L0:=sphereJetTangentEquiv hAtlas J hJ x
  let L:collapseTangentSubmodule x.val≃L[ℝ]collapseTangentSubmodule a.val:=
    hx ▸ L0
  have hLv:(L.symm v).val≠0:=by
    intro hh
    have hz:L.symm v=0:=Subtype.ext hh
    have H:=congrArg L hz
    rw [L.apply_symm_apply,map_zero] at H
    exact hv (congrArg Subtype.val H)
  have hgv:g (Q (Y p))=v:=by rw [hQ0,hg0]
  have hR:=actualSphereActionRadialSmooth P x.val x.property (L.symm v) hLv
  have hS:ContDiffAt ℝ ∞ (fun z=>(actualRadialExp P x.val x.property (L.symm (g (Q (Y z))))).val) p:=by
    rw [←hgv] at hR
    exact hR.comp (f:=fun z=>L.symm (g (Q (Y z)))) p (L.symm.contDiff.contDiffAt.comp p hQV)
  have hN:∀ᶠ z in nhds p,z≠0:=isOpen_compl_singleton.mem_nhds hp
  let N:Vec (Fin (n+1))→RoundSphereType n:=fun z=>if hz:z=0 then y else sphereNormalizePoint z hz
  have hNY:(fun z=>(N z).val)=ᶠ[nhds p]Y:=by
    filter_upwards [hN] with z hz
    simp [N,hz,Y,sphereNormalizePoint]
  have hNc:ContinuousAt N p:=by
    apply tendsto_subtype_rng.mpr
    exact hY.continuousAt.congr_of_eventuallyEq hNY
  have hNp:N p=y:=by simp [N,hp,y]
  have hZ:∀ᶠ z in nhds p,actualRadialExp P a.val a.property (g (Q (N z).val))=N z:=
    hNc.eventually (show ∀ᶠ w in 𝓝 (N p),actualRadialExp P a.val a.property (g (Q w.val))=w by rw [hNp];exact hginv)
  apply hS.congr_of_eventuallyEq
  filter_upwards [hN,hZ,hNY] with z hz hzinv hzy
  have he:actualRadialExp P a.val a.property (g (Q (Y z)))=sphereNormalizePoint z hz:=by
    rw [←hzy]
    simpa [N,hz] using hzinv
  have H:=sphereJetRadialEquivariance P J hJ x (L.symm (g (Q (Y z))))
  have hH:sphereJetPoint J hJ (actualRadialExp P x.val x.property (L.symm (g (Q (Y z)))))=
      actualRadialExp P a.val a.property (L (L.symm (g (Q (Y z))))):=by
    have transport (b : RoundSphereType n) (hb : sphereJetPoint J hJ x = b) (u : collapseTangentSubmodule x.val) :
        actualRadialExp P (sphereJetPoint J hJ x).val (sphereJetPoint J hJ x).property (L0 u) =
        actualRadialExp P b.val b.property ((hb ▸ L0 : collapseTangentSubmodule x.val ≃L[ℝ] collapseTangentSubmodule b.val) u) := by
      subst b; rfl
    exact H.trans (transport a hx _)
  rw [L.apply_symm_apply,he] at hH
  have hE:actualRadialExp P x.val x.property (L.symm (g (Q (Y z))))=e.symm (sphereNormalizePoint z hz):=
    e.injective (hH.trans (e.apply_symm_apply _).symm)
  unfold sphereJetInverseNormalization
  rw [dif_neg hz]
  exact congrArg Subtype.val hE.symm

def sphereJetInverseAmbient {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas)
    (J:SphereJetField n) (hJ:J∈actualIsometryJetClosure F)
    (p:Vec (Fin (n+1))):Vec (Fin (n+1)):=
  sphereJetRadialCutoff (dot p p) • sphereJetInverseNormalization hn P J hJ p

theorem sphereJetInverseAmbient_onSphere {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas)
    (J:SphereJetField n) (hJ:J∈actualIsometryJetClosure F)
    (x:RoundSphereType n):
    sphereJetInverseAmbient hn P J hJ x.val=((sphereJetPointEquiv hn P J hJ).symm x).val:=by
  have hx:x.val≠0:=by intro h;have H:=x.property;rw [h] at H;norm_num [OnSphere,dot] at H
  have h1:sphereJetRadialCutoff 1=1:=sphereJetRadialCutoff.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [sphereJetRadialCutoff]))
  unfold sphereJetInverseAmbient sphereJetInverseNormalization
  rw [show dot x.val x.val=1 from x.property,h1,dif_neg hx,one_smul,sphereNormalizePoint_onSphere]

theorem sphereJetInverseAmbient_smooth {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F)
    (J:SphereJetField n) (hJ:J∈actualIsometryJetClosure F):
    ContDiff ℝ ∞ (sphereJetInverseAmbient hn P J hJ):=by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp:p=0
  · subst p
    have hC:ContinuousAt (fun p:Vec (Fin (n+1))=>dot p p) 0:=selfDotContinuous.continuousAt
    have hsmall:∀ᶠ p:Vec (Fin (n+1)) in nhds 0,dot p p<(1:ℝ)/2:=by
      exact hC.eventually (gt_mem_nhds (show dot (0:Vec (Fin (n+1))) 0<1/2 by norm_num [dot]))
    have he:sphereJetInverseAmbient hn P J hJ=ᶠ[nhds 0](fun _=>0):=by
      filter_upwards [hsmall] with p h
      have hnot:dot p p∉Function.support sphereJetRadialCutoff:=by
        rw [sphereJetRadialCutoff.support_eq]
        intro H
        have H':|dot p p-1|<1/2:=by rw [←Real.dist_eq];exact Metric.mem_ball.mp H
        rw [abs_lt] at H'
        linarith
      have hb : sphereJetRadialCutoff (dot p p)=0 := by by_contra hh;exact hnot hh
      simp [sphereJetInverseAmbient,hb]
    exact contDiffAt_const.congr_of_eventuallyEq he

  · unfold sphereJetInverseAmbient
    have hDot:ContDiff ℝ ∞ (fun p:Vec (Fin (n+1))=>dot p p):=by unfold dot;fun_prop
    exact (sphereJetRadialCutoff.contDiff.comp hDot).contDiffAt.smul
      (sphereJetInverseNormalization_smoothAt hn P hShort J hJ p hp)

def sphereJetDiffeomorphism {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F)
    (J:SphereJetField n) (hJ:J∈actualIsometryJetClosure F):SphereDiffeomorphism (Fin (n+1)) where
  f:=sphereJetAmbientMap J hJ
  inv:=sphereJetInverseAmbient hn P J hJ
  smoothF:=sphereJetAmbientMap_smooth hn P hShort J hJ
  smoothInv:=sphereJetInverseAmbient_smooth hn P hShort J hJ
  intoSphere:=by
    intro x hx
    rw [sphereJetAmbientMap_onSphere J hJ ⟨x,hx⟩]
    exact actualIsometryJetClosure_onSphere J hJ ⟨x,hx⟩
  invIntoSphere:=by
    intro x hx
    rw [sphereJetInverseAmbient_onSphere hn P J hJ ⟨x,hx⟩]
    exact ((sphereJetPointEquiv hn P J hJ).symm ⟨x,hx⟩).property
  leftInverse:=by
    intro x hx
    let X:RoundSphereType n:=⟨x,hx⟩
    rw [sphereJetAmbientMap_onSphere J hJ X]
    change sphereJetInverseAmbient hn P J hJ (sphereJetPointEquiv hn P J hJ X).val=X.val
    rw [sphereJetInverseAmbient_onSphere,(sphereJetPointEquiv hn P J hJ).symm_apply_apply]
  rightInverse:=by
    intro x hx
    let X:RoundSphereType n:=⟨x,hx⟩
    rw [sphereJetInverseAmbient_onSphere hn P J hJ X]
    rw [sphereJetAmbientMap_onSphere]
    exact congrArg Subtype.val ((sphereJetPointEquiv hn P J hJ).apply_symm_apply X)

theorem sphereJetDiffeomorphism_isometry {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F)
    (J:SphereJetField n) (hJ:J∈actualIsometryJetClosure F):
    MetricIsometry F (sphereJetDiffeomorphism hn P hShort J hJ):=
  sphereJetAmbientMap_preservesMetric hn P hShort J hJ

end
end HomogeneousRanders
