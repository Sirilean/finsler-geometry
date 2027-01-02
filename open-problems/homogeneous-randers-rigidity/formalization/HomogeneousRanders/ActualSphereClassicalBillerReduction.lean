import HomogeneousRanders.AbstractActualBillerLinearModel
import HomogeneousRanders.ActualSphereActionSmoothConjugacyUpgrade
import HomogeneousRanders.ActualUniformShortJacobi
import HomogeneousRanders.ActualSphereActionStandardConjugacy
import Mathlib.Algebra.Group.Units.Hom

/-! The original sphere classification reduces to the same pure
classical group-action theorem as the general-manifold extension.
The actual Finsler isometry group is constructed before invoking
it, and the smooth conjugacy and norm transport are proved here. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff

theorem actualLinearSpherePreservingOrthogonal {n : ℕ}
    (L : Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1)))
    (hL : ∀ x,OnSphere x→OnSphere (L x)) : ∀ v,dot (L v) (L v)=dot v v := by
  intro v
  by_cases hv : v=0
  · simp [hv,dot]
  · let r := roundLength v
    have hr : 0<r := roundLengthPositive v hv
    let x := r⁻¹ • v
    have hx : OnSphere x := by
      unfold OnSphere x
      rw [dotSmulLeft,dotSmulRight,←actualRoundLengthSquare]
      change r⁻¹*(r⁻¹*r^2)=1
      field_simp [hr.ne']
    have h := hL x hx
    unfold OnSphere x at h
    rw [map_smul,dotSmulLeft,dotSmulRight] at h
    have hs : r^2=dot v v := actualRoundLengthSquare v
    field_simp [hr.ne'] at h
    nlinarith

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2048 in
theorem actualClassicalSphereActionReductionFromBiller
    (hClass : ClassicalBillerLinearModelGoal.{0}) : ClassicalSphereActionReductionGoal := by
  intro n hn F hHom
  let hAtlas := actualRoundSphereAtlas n
  let P := actualUnitFlowFamily F hAtlas
  have hShort := actualArbitrarySphereUniformShortNonconjugate F
  let K := ActualFinslerIsometryGroup F
  letI := actualIsometryGroupTopology F
  letI := actualIsometryGroup_topological hn P hShort
  letI := actualIsometryGroup_compact hn P hShort
  letI := actualIsometryGroup_T2 F
  let x₀ : RoundSphereType n := ⟨localBasis (0:Fin (n+1)),actualCoordinateBasisSphere _⟩
  letI hKSecond : SecondCountableTopology K := actualIsometryGroup_secondCountable hn P hShort x₀
  letI := actualIsometryGroupMulAction F
  letI := actualIsometryGroup_continuousSMul hn P hShort
  letI := actualIsometryGroup_faithfulSMul F
  let H := actualConnectedGroup K
  letI : SecondCountableTopology H :=
    @TopologicalSpace.Subtype.secondCountableTopology K _ (Subgroup.connectedComponentOfOne K : Set K) hKSecond
  letI : ConnectedSpace H := actualConnectedGroup_connected
  letI : CompactSpace H := actualConnectedGroup_compact
  letI : ContinuousSMul H (RoundSphereType n) := actualConnectedGroup_action_continuous
  letI : FaithfulSMul H (RoundSphereType n) := actualConnectedGroup_action_faithful
  obtain ⟨B⟩ := actualIsometryGroup_billerSphereInput hn P hShort hHom x₀
  obtain ⟨W⟩ := hClass H n hn B
  let ρ : H→* (Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1))) := (Units.coeHom (Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1)))).comp W.φ
  let σ : H→* K := (Subgroup.connectedComponentOfOne K).subtype
  have hσ : Continuous σ := continuous_subtype_val
  have hR : Continuous ρ := by
    change Continuous ((Units.val : (Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1)))ˣ → _) ∘ W.φ)
    exact Units.continuous_val.comp W.continuous
  have hEq : ∀ g:H,∀ x:RoundSphereType n,(W.C ((σ g).val x)).val=ρ g (W.C x).val := by
    intro g x
    change (W.C (g • x)).val=(W.φ g).val (W.C x).val
    exact W.equivariant g x
  have hS : ∀ g:H,∀ x:Vec (Fin (n+1)),OnSphere x→OnSphere (ρ g x) := by
    intro g x hx
    have h := hEq g (W.C.symm ⟨x,hx⟩)
    rw [W.C.apply_symm_apply] at h
    exact h ▸ (W.C ((σ g).val (W.C.symm ⟨x,hx⟩))).property
  have hROrth : ∀ g v,dot (ρ g v) (ρ g v)=dot v v :=
    fun g=>actualLinearSpherePreservingOrthogonal (ρ g) (hS g)
  have hTrans : ∀ x y:RoundSphereType n,∃ g:H,(σ g).val x=y :=
    actualIsometryGroup_connectedComponent_transitive hn P hShort hHom
  obtain ⟨D,hD⟩ := actualSubgroupContinuousConjugacySmoothDiffeomorphism hn P hShort σ hσ ρ hR hROrth W.C hEq hTrans
  let E := actualSphereDiffeomorphismInverse D
  have hInv : ∀ g:H,∀ x y:Vec (Fin (n+1)),OnSphere x→Tangent x y→
      (actualSpherePullbackMetric F E).F (ρ g x) (ρ g y)=(actualSpherePullbackMetric F E).F x y := by
    intro g x y hx hy
    obtain ⟨Q,hQ,hQperm⟩ := (σ g).property
    have hConj : ∀ v,OnSphere v→E.f (ρ g v)=Q.f (E.f v) := by
      intro v hv
      let w := E.f v
      have hw : OnSphere w := E.intoSphere v hv
      have he := hD g ⟨w,hw⟩
      rw [←hQperm] at he
      change D.f (Q.f w)=ρ g (D.f w) at he
      have hDv : D.f w=v := E.leftInverse v hv
      rw [hDv] at he
      rw [←he]
      exact D.leftInverse (Q.f w) (Q.intoSphere w hw)
    exact actualSphereLinearConjugacyPullbackInvariant F E Q hQ (ρ g) (hS g) hConj x y hx hy
  have hStandard : ActualStandardLinearActionRange n (fun g:H=>ρ g) := W.standard
  exact ⟨E,actualStandardLinearRange_metricPresentation (actualSpherePullbackMetric F E) ρ hInv hStandard⟩

theorem actualSphereScalarClassificationFromBiller
    (hClass : ClassicalBillerLinearModelGoal.{0}) : ScalarClassificationGoal :=
  actualScalarClassificationReduction (actualClassicalSphereActionReductionFromBiller hClass)

theorem actualSphereConstantClassificationFromBiller
    (hClass : ClassicalBillerLinearModelGoal.{0}) : ConstantClassificationGoal :=
  actualConstantClassificationReduction (actualClassicalSphereActionReductionFromBiller hClass)

end
end HomogeneousRanders
