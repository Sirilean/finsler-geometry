import HomogeneousRanders.ActualSphereActionPushforwardAverage

/-! Actual isometry averaging is smooth away from the zero
section in the ambient source. The compact group parameter
is sent to the representation matrix and to its inverse
isometry's true single one-jet in the common radial chart. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff

def actualIsometryAverageAmbient {n:ℕ} (F:SphereMetric (Fin (n+1)))
    (μ:@Measure (ActualFinslerIsometryGroup F)
      (@borel (ActualFinslerIsometryGroup F) (actualIsometryGroupTopology F)))
    (ρ:ActualFinslerIsometryGroup F→* (Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1))))
    (a:Vec (Fin (n+1))→Vec (Fin (n+1))) (p:Vec (Fin (n+1))):Vec (Fin (n+1)):=by
  letI:=actualIsometryGroupTopology F
  letI:MeasurableSpace (ActualFinslerIsometryGroup F):=borel _
  exact if hp:p=0 then 0 else
    ∫ A:ActualFinslerIsometryGroup F,ρ A (a (((A⁻¹).val (sphereNormalizePoint p hp)).val)) ∂μ

theorem actualIsometryAverageAmbient_onSphere {n:ℕ} (F:SphereMetric (Fin (n+1)))
    (μ:@Measure (ActualFinslerIsometryGroup F)
      (@borel (ActualFinslerIsometryGroup F) (actualIsometryGroupTopology F)))
    (ρ:ActualFinslerIsometryGroup F→* (Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1))))
    (a:Vec (Fin (n+1))→Vec (Fin (n+1))) (p:RoundSphereType n):
    letI:=actualIsometryGroupTopology F
    letI:MeasurableSpace (ActualFinslerIsometryGroup F):=borel _
    letI:=actualIsometryGroupMulAction F
    actualIsometryAverageAmbient F μ ρ a p.val=actualEquivariantAverage μ ρ (fun q:RoundSphereType n=>a q.val) p:=by
  letI:=actualIsometryGroupTopology F
  letI:MeasurableSpace (ActualFinslerIsometryGroup F):=borel _
  letI:=actualIsometryGroupMulAction F
  have hp:p.val≠0:=by intro h;have H:=p.property;rw [h] at H;norm_num [OnSphere,dot] at H
  simp [actualIsometryAverageAmbient,hp,sphereNormalizePoint_onSphere,actualEquivariantAverage,actualIsometryGroupMulAction]
  rfl

theorem actualIsometryAverageAmbient_smoothAt {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F)
    (μ:@Measure (ActualFinslerIsometryGroup F)
      (@borel (ActualFinslerIsometryGroup F) (actualIsometryGroupTopology F)))
    (ρ:ActualFinslerIsometryGroup F→* (Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1))))
    (a:Vec (Fin (n+1))→Vec (Fin (n+1))) (ha:ContDiff ℝ ∞ a)
    (p:Vec (Fin (n+1))) (hp:p≠0)
    (hμ:letI:=actualIsometryGroupTopology F
      letI:MeasurableSpace (ActualFinslerIsometryGroup F):=borel _
      IsFiniteMeasure μ)
    (hρ:letI:=actualIsometryGroupTopology F;Continuous ρ):
    ContDiffAt ℝ ∞ (actualIsometryAverageAmbient F μ ρ a) p:=by
  letI:=actualIsometryGroupTopology F
  letI:=actualIsometryGroup_topological hn P hShort
  letI:=actualIsometryGroup_T2 F
  letI:=actualIsometryGroup_compact hn P hShort
  letI:=actualIsometryGroup_secondCountable hn P hShort (sphereNormalizePoint p hp)
  letI:MeasurableSpace (ActualFinslerIsometryGroup F):=borel _
  letI:BorelSpace (ActualFinslerIsometryGroup F):=⟨rfl⟩
  letI:=hμ
  obtain ⟨x,Ψ,hΨ,hnear⟩:=actualSphereJet_uniformLocalFormula hn P hShort p hp
  let H:=Vec (Fin (n+1))×(Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1)))
  let M:=Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1))
  let J:=fun A:ActualFinslerIsometryGroup F=>actualIsometryJetField A⁻¹
  have hJ:Continuous J:=by
    have he:J=(fun A:ActualFinslerIsometryGroup F=>(actualIsometryFieldHomeomorph hn P hShort A).val) ∘ Inv.inv:=by
      funext A
      exact (actualIsometryFieldHomeomorph_apply hn P hShort A⁻¹).symm
    rw [he]
    exact (continuous_subtype_val.comp (actualIsometryFieldHomeomorph hn P hShort).continuous).comp continuous_inv
  let θ:=fun A:ActualFinslerIsometryGroup F=>(ρ A,(sphereJetValue (J A) x,sphereJetLinear (J A) x))
  have hθ:Continuous θ:=hρ.prodMk (((sphereJetValue_continuous x).comp hJ).prodMk ((sphereJetLinear_continuousInField x).comp hJ))
  let T:=fun z:Vec (Fin (n+1))×(M×H)=>z.2.1 (a (Ψ (z.1,z.2.2)))
  have hT:ContDiff ℝ ∞ T:=
    (contDiff_fst.comp contDiff_snd).clm_apply (ha.comp (hΨ.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))))
  letI:MeasurableSpace (M×H):=borel _
  letI:BorelSpace (M×H):=⟨rfl⟩
  have hS:=actualSmoothPushforwardIntegral μ θ hθ T hT
  have hNo:∀ᶠ z in nhds p,z≠0:=isOpen_compl_singleton.mem_nhds hp
  have he:(fun z=>∫ A:ActualFinslerIsometryGroup F,T (z,θ A) ∂μ)=ᶠ[nhds p]actualIsometryAverageAmbient F μ ρ a:=by
    filter_upwards [hnear,hNo] with z hz hzn
    unfold actualIsometryAverageAmbient
    rw [dif_neg hzn]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun A=>by
      have hJA:J A∈actualIsometryJetClosure F:=subset_closure ⟨A⁻¹,rfl⟩
      have he:=hz (J A) hJA
      unfold sphereJetNormalizationFunction at he
      rw [dif_neg hzn] at he
      unfold T θ
      dsimp only
      rw [←he]
      rfl
  exact hS.contDiffAt.congr_of_eventuallyEq he.symm

end
end HomogeneousRanders
