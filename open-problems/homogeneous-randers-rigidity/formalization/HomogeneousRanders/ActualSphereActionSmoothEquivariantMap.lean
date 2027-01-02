import HomogeneousRanders.ActualQuotientIsometryLift
import HomogeneousRanders.ActualSphereActionSubgroupHaarSmooth

/-! Construct a genuine smooth equivariant sphere map from a
continuous equivariant conjugacy to an orthogonal action.
Uniform approximation, normalized left Haar averaging and
radial normalization are all explicit. The classification
 theorem itself is not assumed or proved here. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff

theorem actualSubgroupContinuousConjugacySmoothMap {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F)
    {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    (σ:G→*ActualFinslerIsometryGroup F)
    (hσ:letI:=actualIsometryGroupTopology F;Continuous σ)
    (ρ:G→* (Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1)))) (hρ:Continuous ρ)
    (hOrth:∀ g v,dot (ρ g v) (ρ g v)=dot v v)
    (C:RoundSphereType n≃ₜRoundSphereType n)
    (hC:∀ g:G,∀ x:RoundSphereType n,(C ((σ g).val x)).val=ρ g (C x).val):
    ∃ b:Vec (Fin (n+1))→Vec (Fin (n+1)),ContDiff ℝ ∞ b ∧
      (∀ x,OnSphere x→OnSphere (b x)) ∧
      ∀ g:G,∀ x:RoundSphereType n,b ((σ g).val x).val=ρ g (b x.val):=by
  letI:=actualSubgroupSphereAction σ
  letI:=actualSubgroupSphereAction_continuous hn P hShort σ hσ
  letI:=actualCoordinateSphereCompactSpace n
  letI:MeasurableSpace G:=borel G
  letI:BorelSpace G:=⟨rfl⟩
  let K0:TopologicalSpace.PositiveCompacts G:=⟨⟨univ,isCompact_univ⟩,by simp⟩
  let μ:=Measure.haarMeasure K0
  letI:IsProbabilityMeasure μ:=⟨Measure.haarMeasure_self⟩
  let f:=fun x:RoundSphereType n=>(C x).val
  have hf:Continuous f:=continuous_subtype_val.comp C.continuous
  have hf0:∀ x:RoundSphereType n,f x≠0:=by
    intro x h
    have H:OnSphere (f x):=(C x).property
    rw [h] at H
    norm_num [OnSphere,dot] at H
  have hR:IsCompact (Set.range (fun x:RoundSphereType n=>‖f x‖)):=isCompact_range (continuous_norm.comp hf)
  letI : Nonempty (RoundSphereType n) := ⟨⟨actualStereoX 1 0,actualStereoXUnit 1 (by norm_num) 0⟩⟩
  obtain ⟨m,hm,hmin⟩:=hR.exists_isMinOn (Set.range_nonempty _) continuous_id.continuousOn
  have hmpos:0<m:=by
    obtain ⟨x,hx⟩:=hm
    rw [←hx]
    exact norm_pos_iff.mpr (hf0 x)
  have hmBound:∀ x:RoundSphereType n,m≤‖f x‖:=fun x=>hmin ⟨x,rfl⟩
  obtain ⟨M,hM,hMbound⟩:=actualEquivariantAverage_bound ρ hρ
  let K:Set (Vec (Fin (n+1))):={x|OnSphere x}
  obtain ⟨a,ha,hApprox⟩:=actualCompactContinuousSmoothApproximation K
    (actualCoordinateSphereCompact n) f hf (m/(2*M)) (div_pos hmpos (by positivity))
  let B:=actualSubgroupAverageAmbient μ σ ρ a
  have hB:∀ p:Vec (Fin (n+1)),p≠0→ContDiffAt ℝ ∞ B p:=
    fun p hp=>actualSubgroupAverageAmbient_smoothAt hn P hShort μ σ hσ ρ hρ a ha p hp
  have hEq:∀ g:G,∀ x:RoundSphereType n,B ((σ g).val x).val=ρ g (B x.val):=by
    intro g x
    unfold B
    rw [actualSubgroupAverageAmbient_onSphere,actualSubgroupAverageAmbient_onSphere]
    exact actualEquivariantAverage_equivariant μ ρ hρ (fun y:RoundSphereType n=>a y.val)
      (ha.continuous.comp continuous_subtype_val) g x
  have hErr:∀ x:RoundSphereType n,‖B x.val-f x‖≤m/2:=by
    intro x
    unfold B
    rw [actualSubgroupAverageAmbient_onSphere]
    have h:=actualEquivariantAverage_uniformError μ ρ hρ (fun y:RoundSphereType n=>a y.val) f
      (ha.continuous.comp continuous_subtype_val) hC M (m/(2*M)) hM.le (by positivity)
      hMbound (fun y=>(hApprox y).le) x
    convert h using 1
    field_simp [hM.ne']
  have hNZ:∀ x:RoundSphereType n,B x.val≠0:=by
    intro x h
    have H:=hErr x
    rw [h,zero_sub,norm_neg] at H
    linarith [hmBound x]
  let D:=fun z:Vec (Fin (n+1))=>(roundLength (B z))⁻¹ • B z
  have hD:∀ x:RoundSphereType n,ContDiffAt ℝ ∞ D x.val:=by
    intro x
    have hx:x.val≠0:=by intro h;have H:=x.property;rw [h] at H;norm_num [OnSphere,dot] at H
    have hBN:=hB x.val hx
    have hL:ContDiffAt ℝ ∞ roundLength (B x.val):=by
      unfold roundLength
      exact (show ContDiff ℝ ∞ (fun z:Vec (Fin (n+1))=>dot z z) by unfold dot;fun_prop).contDiffAt.sqrt
        (roundDotSelfPositive _ (hNZ x)).ne'
    exact ((hL.comp x.val hBN).inv (roundLengthPositive _ (hNZ x)).ne').smul hBN
  obtain ⟨b,hb,hbSupport,hbEq⟩:=sphereRadialSmoothCompactExtension n D
    (fun x hx=>⟨D,hD ⟨x,hx⟩,Filter.Eventually.of_forall (fun _ _=>rfl)⟩)
  refine ⟨b,hb,?_,?_⟩
  · intro x hx
    rw [←hbEq hx]
    exact normalizedRoundDirection (B x) (hNZ ⟨x,hx⟩)
  · intro g x
    rw [←hbEq ((σ g).val x).property,←hbEq x.property]
    unfold D
    rw [hEq g x,show roundLength (ρ g (B x.val))=roundLength (B x.val) by unfold roundLength;rw [hOrth],map_smul]

end
end HomogeneousRanders
