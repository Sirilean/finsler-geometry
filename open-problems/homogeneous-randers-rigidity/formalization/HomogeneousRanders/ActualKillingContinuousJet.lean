import HomogeneousRanders.ActualUniformShortJacobi
import HomogeneousRanders.ActualSphereActionUniformRadialFormula
import HomogeneousRanders.ActualSphereActionPushforwardAverage

/-! The original KillingVariation assumes separate smooth orbits,
not joint smoothness. The true compact pointwise isometry group
and its faithful finite jet supply continuous jets (without assuming
their parameter derivatives). -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped ContDiff

def actualKillingGroupCurve {n : ℕ} {F : SphereMetric (Fin (n+1))}
    (X : KillingVariation F) (t : ℝ) : ActualFinslerIsometryGroup F :=
  ⟨actualSpherePermutation (X.flow t),X.flow t,X.isometric t,rfl⟩

theorem actualKillingGroupCurveContinuous {n : ℕ} {F : SphereMetric (Fin (n+1))}
    (X : KillingVariation F) :
    letI := actualIsometryGroupTopology F
    Continuous (actualKillingGroupCurve X) := by
  letI := actualIsometryGroupTopology F
  apply (actualIsometryGroupValueHomeomorph F).isInducing.continuous_iff.mpr
  apply Continuous.subtype_mk
  apply continuous_pi
  intro x
  exact ((X.smoothOrbit x.val x.property).continuous).subtype_mk _

theorem actualKillingGroupCurveIdentity {n : ℕ} {F : SphereMetric (Fin (n+1))}
    (X : KillingVariation F) :
    actualKillingGroupCurve X 0=1 := by
  apply actualFinslerIsometryGroup_effective F
  intro x
  apply Subtype.ext
  exact X.initial x.val x.property

theorem actualKillingGroupCurveLaw {n : ℕ} {F : SphereMetric (Fin (n+1))}
    (X : KillingVariation F) (s t : ℝ) :
    actualKillingGroupCurve X (s+t)=actualKillingGroupCurve X s*actualKillingGroupCurve X t := by
  apply actualFinslerIsometryGroup_effective F
  intro x
  apply Subtype.ext
  exact X.groupLaw s t x.val x.property

theorem actualKillingJetFieldContinuous {n : ℕ} (hn : 1<n)
    {F : SphereMetric (Fin (n+1))} (X : KillingVariation F) :
    Continuous (fun t=>actualIsometryJetField (actualKillingGroupCurve X t)) := by
  letI := actualIsometryGroupTopology F
  let P := actualUnitFlowFamily F (actualRoundSphereAtlas n)
  let hShort := actualArbitrarySphereUniformShortNonconjugate F
  let H := actualIsometryFieldHomeomorph hn P hShort
  have he : (fun t=>actualIsometryJetField (actualKillingGroupCurve X t))=
      (fun t=>(H (actualKillingGroupCurve X t)).val) := by
    funext t
    exact (actualIsometryFieldHomeomorph_apply hn P hShort _).symm
  rw [he]
  exact continuous_subtype_val.comp (H.continuous.comp (actualKillingGroupCurveContinuous X))

abbrev KillingJetParameter (n : ℕ) :=
  Vec (Fin (n+1))×(Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1)))

theorem actualKillingSmoothLocalJetFormula {n : ℕ} (hn : 1<n)
    {F : SphereMetric (Fin (n+1))} (X : KillingVariation F)
    (p : Vec (Fin (n+1))) (hp : OnSphere p) :
    ∃ θ : ℝ→KillingJetParameter n,
      ∃ Ψ : Vec (Fin (n+1))×KillingJetParameter n→Vec (Fin (n+1)),
      Continuous θ ∧ ContDiff ℝ ∞ Ψ ∧
      ∀ᶠ z in nhds p,OnSphere z→∀ t, (X.flow t).f z=Ψ (z,θ t) := by
  have hpn : p≠0 := by intro h;rw [h] at hp;simp [OnSphere,dot] at hp
  let P := actualUnitFlowFamily F (actualRoundSphereAtlas n)
  let hS := actualArbitrarySphereUniformShortNonconjugate F
  obtain ⟨x,Ψ,hΨ,hE⟩ := actualSphereJet_uniformLocalFormula hn P hS p hpn
  let J := fun t=>actualIsometryJetField (actualKillingGroupCurve X t)
  let θ := fun t=>(sphereJetValue (J t) x,sphereJetLinear (J t) x)
  have hJ := actualKillingJetFieldContinuous hn X
  have hθ : Continuous θ := ((sphereJetValue_continuous x).comp hJ).prodMk
    ((sphereJetLinear_continuousInField x).comp hJ)
  refine ⟨θ,Ψ,hθ,hΨ,?_⟩
  filter_upwards [hE] with z hz hzs t
  have hJt : J t∈actualIsometryJetClosure F := subset_closure ⟨actualKillingGroupCurve X t,rfl⟩
  have hzn : z≠0 := by intro h;rw [h] at hzs;simp [OnSphere,dot] at hzs
  have h := hz (J t) hJt
  unfold sphereJetNormalizationFunction at h
  rw [dif_neg hzn,sphereNormalizePoint_onSphere (⟨z,hzs⟩ : RoundSphereType n)] at h
  exact h

end
end HomogeneousRanders
