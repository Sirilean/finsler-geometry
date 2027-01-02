import HomogeneousRanders.ActualSphereActionUniformRadialFormula
import HomogeneousRanders.ActualSphereActionPushforwardAverage
import HomogeneousRanders.ActualSphereActionFiniteJetTopology

/-! The radial extension of each genuine sphere isometry is
the identity when the isometry is the identity. Its spatial
derivative depends jointly continuously on the actual
isometry and the nonzero ambient point. This is a direct
consequence of the previously constructed common smooth
finite-jet radial formula, not a Lie-group regularity theorem. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff

def actualIsometryRadialExtension {n:ℕ} {F:SphereMetric (Fin (n+1))}
    (A:ActualFinslerIsometryGroup F) (p:Vec (Fin (n+1))):Vec (Fin (n+1)):=
  roundLength p • sphereJetNormalizationFunction (actualIsometryJetField A)
    (subset_closure ⟨A,rfl⟩) p

theorem actualIsometryRadialExtension_onSphere {n:ℕ} {F:SphereMetric (Fin (n+1))}
    (A:ActualFinslerIsometryGroup F) (x:RoundSphereType n):
    actualIsometryRadialExtension A x.val=(A.val x).val:=by
  have hx:x.val≠0:=by intro h;have H:=x.property;rw [h] at H;norm_num [OnSphere,dot] at H
  have hR:roundLength x.val=1:=by unfold roundLength;rw [show dot x.val x.val=1 from x.property];norm_num
  unfold actualIsometryRadialExtension sphereJetNormalizationFunction
  rw [hR,one_smul,dif_neg hx,sphereNormalizePoint_onSphere]
  rfl

theorem actualIsometryRadialExtension_identity {n:ℕ} {F:SphereMetric (Fin (n+1))}:
    actualIsometryRadialExtension (1:ActualFinslerIsometryGroup F)=id:=by
  funext p
  by_cases hp:p=0
  · simp [hp,actualIsometryRadialExtension,sphereJetNormalizationFunction]
  · unfold actualIsometryRadialExtension sphereJetNormalizationFunction
    rw [dif_neg hp]
    change roundLength p • ((roundLength p)⁻¹ • p)=p
    rw [smul_smul,mul_inv_cancel₀ (roundLengthPositive _ hp).ne',one_smul]

theorem actualIsometryRadialExtension_smoothAt {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F)
    (A:ActualFinslerIsometryGroup F) (p:Vec (Fin (n+1))) (hp:p≠0):
    ContDiffAt ℝ ∞ (actualIsometryRadialExtension A) p:=by
  have hL:ContDiffAt ℝ ∞ roundLength p:=by
    unfold roundLength
    exact (show ContDiff ℝ ∞ (fun z:Vec (Fin (n+1))=>dot z z) by unfold dot;fun_prop).contDiffAt.sqrt
      (roundDotSelfPositive _ hp).ne'
  exact hL.smul (sphereJetNormalizationFunction_smoothAt hn P hShort
    (actualIsometryJetField A) (subset_closure ⟨A,rfl⟩) p hp)

theorem actualIsometryRadialExtension_jointDerivative {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F)
    (A:ActualFinslerIsometryGroup F) (p:Vec (Fin (n+1))) (hp:p≠0):
    letI:=actualIsometryGroupTopology F
    ContinuousAt (fun z:ActualFinslerIsometryGroup F×Vec (Fin (n+1))=>
      fderiv ℝ (actualIsometryRadialExtension z.1) z.2) (A,p):=by
  letI:=actualIsometryGroupTopology F
  obtain ⟨x,Ψ,hΨ,hnear⟩:=actualSphereJet_uniformLocalFormula hn P hShort p hp
  have hL : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ roundLength z := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hp] with z hz
    unfold roundLength
    exact (show ContDiff ℝ ∞ (fun z:Vec (Fin (n+1))=>dot z z) by unfold dot;fun_prop).contDiffAt.sqrt
      (roundDotSelfPositive _ hz).ne'
  obtain ⟨R,U,hR,hU,hRep⟩:=actualOpenSmoothRepresentativePair roundLength (fun _:Vec (Fin (n+1))=>(0:ℝ)) p hL
    (Eventually.of_forall fun _ => contDiffAt_const)
  let E:=Vec (Fin (n+1))
  let V:=E×(E→L[ℝ]E)
  let Φ:=fun z:E×V=>R z.1 • Ψ z
  have hΦ:ContDiff ℝ ∞ Φ:=(hR.comp contDiff_fst).smul hΨ
  let J:=fun A:ActualFinslerIsometryGroup F=>actualIsometryJetField A
  have hJ:Continuous J:=by
    have he:J=(fun A:ActualFinslerIsometryGroup F=>(actualIsometryFieldHomeomorph hn P hShort A).val):=
      funext fun A=>(actualIsometryFieldHomeomorph_apply hn P hShort A).symm
    rw [he]
    exact continuous_subtype_val.comp (actualIsometryFieldHomeomorph hn P hShort).continuous
  let θ:=fun A:ActualFinslerIsometryGroup F=>(sphereJetValue (J A) x,sphereJetLinear (J A) x)
  have hθ:Continuous θ:=((sphereJetValue_continuous x).comp hJ).prodMk ((sphereJetLinear_continuousInField x).comp hJ)
  obtain ⟨U0,hU0,hUo,hUp⟩:=mem_nhds_iff.mp (hnear.and hRep)
  have hEq:∀ z∈U0,∀ A:ActualFinslerIsometryGroup F,actualIsometryRadialExtension A z=Φ (z,θ A):=by
    intro z hz A
    have H:=hU0 hz
    unfold actualIsometryRadialExtension Φ θ J
    rw [H.1 _ (subset_closure ⟨A,rfl⟩),H.2.1]
  let I:E→L[ℝ]E×V:=ContinuousLinearMap.inl ℝ E V
  have hI:∀ v:V,∀ z:E,HasFDerivAt (fun q:E=>(q,v)) I z:=by
    intro v z
    exact (hasFDerivAt_id z).prodMk (hasFDerivAt_const v z)
  have hD:∀ z∈U0,∀ A:ActualFinslerIsometryGroup F,
      fderiv ℝ (actualIsometryRadialExtension A) z=(fderiv ℝ Φ (z,θ A)).comp I:=by
    intro z hz A
    have H:=((hΦ.differentiable (by simp) (z,θ A)).hasFDerivAt.comp z (hI (θ A) z))
    have He:actualIsometryRadialExtension A=ᶠ[nhds z](fun w=>Φ (w,θ A)):=by
      filter_upwards [hUo.mem_nhds hz] with w hw
      exact hEq w hw A
    exact (H.congr_of_eventuallyEq He).fderiv
  have hC:Continuous (fun z:ActualFinslerIsometryGroup F×E=>
      (fderiv ℝ Φ (z.2,θ z.1)).comp I):=
    ((hΦ.continuous_fderiv (by simp)).comp (continuous_snd.prodMk (hθ.comp continuous_fst))).clm_comp continuous_const
  apply hC.continuousAt.congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.eventually (hUo.mem_nhds hUp)] with z hz
  exact (hD z.2 hz z.1)

end
end HomogeneousRanders
