import HomogeneousRanders.ActualSphereActionHaarSmoothRealization

/-! The connected isometry component, or any genuine compact
subgroup, may be averaged without extending its standard
linear representation to the disconnected full isometry group. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff

def actualSubgroupAverageAmbient {n:ℕ} {F:SphereMetric (Fin (n+1))}
    {G:Type*} [Group G] [MeasurableSpace G] (μ:Measure G)
    (σ:G→*ActualFinslerIsometryGroup F)
    (ρ:G→* (Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1))))
    (a:Vec (Fin (n+1))→Vec (Fin (n+1))) (p:Vec (Fin (n+1))):Vec (Fin (n+1)):=
  if hp:p=0 then 0 else ∫ A:G,ρ A (a (((σ A⁻¹).val (sphereNormalizePoint p hp)).val)) ∂μ

theorem actualSubgroupAverageAmbient_smoothAt {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F)
    {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ:Measure G) [IsFiniteMeasure μ]
    (σ:G→*ActualFinslerIsometryGroup F)
    (hσ:letI:=actualIsometryGroupTopology F;Continuous σ)
    (ρ:G→* (Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1)))) (hρ:Continuous ρ)
    (a:Vec (Fin (n+1))→Vec (Fin (n+1))) (ha:ContDiff ℝ ∞ a)
    (p:Vec (Fin (n+1))) (hp:p≠0):
    ContDiffAt ℝ ∞ (actualSubgroupAverageAmbient μ σ ρ a) p:=by
  letI:=actualIsometryGroupTopology F
  obtain ⟨x,Ψ,hΨ,hnear⟩:=actualSphereJet_uniformLocalFormula hn P hShort p hp
  let H:=Vec (Fin (n+1))×(Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1)))
  let M:=Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1))
  let J:=fun A:G=>actualIsometryJetField (σ A⁻¹)
  have hJ:Continuous J:=by
    have he:J=(fun A:ActualFinslerIsometryGroup F=>(actualIsometryFieldHomeomorph hn P hShort A).val) ∘ σ ∘ Inv.inv:=by
      funext A
      exact (actualIsometryFieldHomeomorph_apply hn P hShort (σ A⁻¹)).symm
    rw [he]
    exact (continuous_subtype_val.comp (actualIsometryFieldHomeomorph hn P hShort).continuous).comp (hσ.comp continuous_inv)
  let θ:=fun A:G=>(ρ A,(sphereJetValue (J A) x,sphereJetLinear (J A) x))
  have hθ:Continuous θ:=hρ.prodMk (((sphereJetValue_continuous x).comp hJ).prodMk ((sphereJetLinear_continuousInField x).comp hJ))
  let T:=fun z:Vec (Fin (n+1))×(M×H)=>z.2.1 (a (Ψ (z.1,z.2.2)))
  have hT:ContDiff ℝ ∞ T:=
    (contDiff_fst.comp contDiff_snd).clm_apply (ha.comp (hΨ.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))))
  letI:MeasurableSpace (M×H):=borel _
  letI:BorelSpace (M×H):=⟨rfl⟩
  have hS:=actualSmoothPushforwardIntegral μ θ hθ T hT
  have hNo:∀ᶠ z in nhds p,z≠0:=isOpen_compl_singleton.mem_nhds hp
  have he:(fun z=>∫ A:G,T (z,θ A) ∂μ)=ᶠ[nhds p]actualSubgroupAverageAmbient μ σ ρ a:=by
    filter_upwards [hnear,hNo] with z hz hzn
    unfold actualSubgroupAverageAmbient
    rw [dif_neg hzn]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun A=>by
      have hJA:J A∈actualIsometryJetClosure F:=subset_closure ⟨σ A⁻¹,rfl⟩
      have he:=hz (J A) hJA
      unfold sphereJetNormalizationFunction at he
      rw [dif_neg hzn] at he
      unfold T θ
      dsimp only
      rw [←he]
      rfl
  exact hS.contDiffAt.congr_of_eventuallyEq he.symm

def actualSubgroupSphereAction {n:ℕ} {F:SphereMetric (Fin (n+1))}
    {G:Type*} [Group G] (σ:G→*ActualFinslerIsometryGroup F):MulAction G (RoundSphereType n) where
  smul:=fun A x=>(σ A).val x
  one_smul:=by intro x;change (σ 1).val x=x;rw [map_one];rfl
  mul_smul:=by intro A B x;change (σ (A*B)).val x=(σ A).val ((σ B).val x);rw [map_mul];rfl

theorem actualSubgroupSphereAction_continuous {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F)
    {G:Type*} [Group G] [TopologicalSpace G]
    (σ:G→*ActualFinslerIsometryGroup F) (hσ:letI:=actualIsometryGroupTopology F;Continuous σ):
    letI:=actualSubgroupSphereAction σ
    ContinuousSMul G (RoundSphereType n):=by
  letI:=actualIsometryGroupTopology F
  letI:=actualSubgroupSphereAction σ
  exact ⟨(actualIsometryGroup_action_continuous hn P hShort).comp ((hσ.comp continuous_fst).prodMk continuous_snd)⟩

theorem actualSubgroupAverageAmbient_onSphere {n:ℕ} {F:SphereMetric (Fin (n+1))}
    {G:Type*} [Group G] [MeasurableSpace G] (μ:Measure G)
    (σ:G→*ActualFinslerIsometryGroup F)
    (ρ:G→* (Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1))))
    (a:Vec (Fin (n+1))→Vec (Fin (n+1))) (p:RoundSphereType n):
    letI:=actualSubgroupSphereAction σ
    actualSubgroupAverageAmbient μ σ ρ a p.val=actualEquivariantAverage μ ρ (fun q:RoundSphereType n=>a q.val) p:=by
  letI:=actualSubgroupSphereAction σ
  have hp:p.val≠0:=by intro h;have H:=p.property;rw [h] at H;norm_num [OnSphere,dot] at H
  unfold actualSubgroupAverageAmbient
  rw [dif_neg hp,sphereNormalizePoint_onSphere]
  rfl

end
end HomogeneousRanders
