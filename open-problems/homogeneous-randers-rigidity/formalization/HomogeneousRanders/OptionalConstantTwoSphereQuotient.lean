import HomogeneousRanders.AbstractActualHomogeneousScalarQuotientClassification
import HomogeneousRanders.AbstractActualBillerCoverInput
import HomogeneousRanders.AbstractActualSmoothGroupOrbit
import HomogeneousRanders.AbstractActualUniversalSphere

/-! Optional post-freeze construction: the constant-curvature general-atlas
two-dimensional quotient case. The only external input is the same explicitly
named classical sphere-action theorem as in the verified 848-module project.
This extension is a source candidate, not compiled evidence. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff Manifold
universe u v w
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  {E : Type w} [TopologicalSpace E] [T2Space E] [SimplyConnectedSpace E] [CompactSpace E]
  (p : E→M) (hLocal : IsLocalHomeomorph p)
local notation "B" => abstractPullbackFinslerAtlas A p hLocal
local notation "K" => AbstractActualIsometryGroup B
local instance optionalConstantBillerTopology : TopologicalSpace K := abstractActualIsometryTopology B
local notation "N" => abstractCoverProjectableIsometryGroup A p hLocal
local notation "V" => Vec (Fin (n+1))

private abbrev optionalConstantEndMonoid (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Monoid (E →L[ℝ] E) := inferInstance

local instance optionalConstantEndMonoidInst (m : ℕ) :
    Monoid (Vec (Fin (m+1)) →L[ℝ] Vec (Fin (m+1))) := optionalConstantEndMonoid (Vec (Fin (m+1)))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem optionalActualConstantBillerStandardPresentation
    (hClass : ClassicalBillerLinearModelGoal.{w})
    (G : AbstractActualCompleteFlow (AbstractAtlasGeo B)) (hn : 2≤n)
    (hK : AbstractAtlasConstantFlag B 1)
    (hp : IsCoveringMap p) (hE : ActualLocalPathBasis E) (hH : AbstractAtlasHomogeneous A)
    (C₀ : E≃ₜRoundSphereType n) :
    ∃ D : AbstractRoundAtlasDiffeomorphism B,
      let F := abstractActualRoundSphereMetric B D
      Homogeneous F ∧ ActualStandardSpherePresentation n F ∧ ConstantFlag n F 1 := by
  letI := abstractActualIsometryCompact B G hn hK
  letI := abstractActualIsometryHausdorff B hn
  letI := abstractActualIsometryTopologicalGroup B G hn hK
  letI := abstractActualIsometrySecondCountable B G hn hK
  letI : CompactSpace N := isCompact_iff_compactSpace.mp
    (abstractCoverProjectableGroupClosed A p hLocal G hn hK hp).isCompact
  letI : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology (N : Set K)
  letI := abstractCoverProjectableGroupContinuousAction A p hLocal G hn hK
  let S := Subgroup.connectedComponentOfOne N
  letI : SecondCountableTopology S := TopologicalSpace.Subtype.secondCountableTopology (S : Set N)
  letI : ConnectedSpace S := actualConnectedGroup_connected
  letI : CompactSpace S := actualConnectedGroup_compact
  letI : ContinuousSMul S E := actualConnectedGroup_action_continuous
  have hTrans : ∀ x y : E,∃ g:S,g • x=y :=
    abstractActualConnectedProjectableTransitive A p hLocal G hn hK hp hE hH
  letI := abstractActualConjugatedSphereAction (G:=S) C₀
  obtain ⟨I₀⟩ := abstractActualCoverBillerInput A p hLocal G hn hK hp hE hH C₀
  obtain ⟨W⟩ := hClass S n (by omega) I₀
  let C := C₀.trans W.C
  have hLinear : ∀ g:S,∀ x:E,(C (g • x)).val=(W.φ g).val (C x).val := by
    intro g x
    have h := W.equivariant g (C₀ x)
    change (W.C (C₀ (g • C₀.symm (C₀ x)))).val=(W.φ g).val (W.C (C₀ x)).val at h
    rw [C₀.symm_apply_apply] at h
    exact h
  let φ := W.φ
  have hφContinuous := W.continuous
  have hφFaithful := W.faithful
  have hStandard := W.standard
  letI := abstractActualConjugatedSphereAction (G:=S) C
  letI := abstractActualConjugatedSphereActionContinuous (G:=S) C
  have hφAct : ∀ g:S,∀ x:RoundSphereType n,(g • x).val=(φ g).val x.val := by
    intro g x
    have h := hLinear g (C.symm x)
    change (C (g • C.symm x)).val=(φ g).val (C (C.symm x)).val at h
    rw [C.apply_symm_apply] at h
    exact h
  let σ := fun g:S=>abstractActualIsometryRepresentative B g.val.val
  have hσ : ∀ g:S,∀ x:E,(σ g).base x=g • x := by
    intro g x
    change (abstractActualIsometryRepresentative B g.val.val).base x=g.val.val.val x
    rw [abstractActualIsometryRepresentativeBase]
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  let Cmp : TopologicalSpace.PositiveCompacts S := ⟨⟨univ,isCompact_univ⟩,by simp⟩
  let μ := Measure.haarMeasure Cmp
  letI : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let x₀ := Classical.choice (inferInstance : Nonempty E)
  obtain ⟨D,hD⟩ := abstractActualTopologicalStandardModelUpgrade B G σ hσ φ hφContinuous hφFaithful
    hn hK μ C (fun g x=>by change C (g • x)=C (g • C.symm (C x));rw [C.symm_apply_apply])
    hφAct hTrans x₀
  have hEq : ∀ g:S,∀ x:E,(D.base ((σ g).base x)).val=(φ g).val (D.base x).val := by
    intro g x
    rw [hD,hσ]
    exact hLinear g x
  let F := abstractActualRoundSphereMetric B D
  have hInv := abstractActualRoundLinearActionInvariant B D σ (fun g=>(φ g).val) hEq
  have hSphere : ∀ g:S,∀ x:V,OnSphere x→OnSphere ((φ g).val x) := by
    intro g x hx
    exact hφAct g ⟨x,hx⟩ ▸ (g • (⟨x,hx⟩:RoundSphereType n)).property
  have hLinearTrans : ∀ x y:V,OnSphere x→OnSphere y→∃ g:S,(φ g).val x=y := by
    intro x y hx hy
    obtain ⟨g,hg⟩ := hTrans (D.base.symm ⟨x,hx⟩) (D.base.symm ⟨y,hy⟩)
    refine ⟨g,?_⟩
    have h := hEq g (D.base.symm ⟨x,hx⟩)
    rw [hσ,hg,D.base.apply_symm_apply,D.base.apply_symm_apply] at h
    exact h.symm
  exact ⟨D,actualLinearModelHomogeneous φ F hSphere hInv hLinearTrans,
    actualStandardLinearRange_metricPresentation F _ hInv hStandard,abstractActualRoundConstantFlag B D 1 hK⟩

/-- The same actual connected projectable action, specialized to constant
flag curvature. The commutation follows from the finite deck subgroup
and connectedness, not a new geometric premise. -/
theorem optionalActualConstantCoverCentralizerTransitive
    (G : AbstractActualCompleteFlow (AbstractAtlasGeo B)) (hn : 2≤n)
    (hK : AbstractAtlasConstantFlag B 1)
    (hp : IsCoveringMap p) (hE : ActualLocalPathBasis E)
    (hH : AbstractAtlasHomogeneous A) :
    AbstractActualCoverCentralizerTransitive A p hp := by
  letI := abstractActualIsometryTopologicalGroup B G hn hK
  intro x y
  obtain ⟨g,hg⟩ := abstractActualConnectedProjectableTransitive A p hLocal G hn hK hp hE hH x y
  let ψ := abstractActualIsometryRepresentative B g.val.val
  have hψ : ψ.base=g.val.val.val := abstractActualIsometryRepresentativeBase B _
  refine ⟨ψ,by rwa [hψ],?_⟩
  intro k hk z
  let τ := abstractCoverActualDeckIsometry A p hLocal (⟨k,hk⟩ : ActualDeck p)
  let d : AbstractActualIsometryGroup B := ⟨k,⟨τ,rfl⟩⟩
  let a : abstractActualCoverDeckSubgroup A p hLocal := ⟨d,hk⟩
  have hC := abstractActualConnectedProjectableCentralizesDeck A p hLocal G hn hK hp x g a
  have he := congrArg (fun L : AbstractActualIsometryGroup B=>L.val z) hC
  change g.val.val.val (k z)=k (g.val.val.val z) at he
  rw [hψ]
  exact he

end
end HomogeneousRanders

namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v w

/-- A constant flag curvature one metric, with genuine unit-sphere
coordinates in dimension two, has zero navigation wind. -/
theorem optionalTwoSphereNavigationWindZero (W : CWMatrix 2) (b : ℝ)
    (hW : Skew W) (hb : ConstantLength W b) (hb0 : 0≤b) : b=0 := by
  by_contra h
  have hp : 0<b := lt_of_le_of_ne hb0 (Ne.symm h)
  obtain ⟨hJ,hJ₂⟩ := actualWindComplexMatrix W b hW hb hp
  have hEven := actualOrthogonalComplexEven 3 (b⁻¹ • W) hJ hJ₂
  obtain ⟨k,hk⟩ := hEven
  omega

/-- In three ambient real dimensions, the complex and quaternionic
round CW algebra alternatives are impossible. -/
theorem optionalTwoSphereRoundDeckAlgebra
    (Γ : Set (CWMatrix 2)) (W : CWMatrix 2)
    (h : AbstractNormalizedDeckAlgebraForms Γ W 0) :
    ∀ U∈Γ,U=1∨U= -1 := by
  rcases h.2 rfl with hR|⟨J,hJ,hJ₂,_⟩|⟨J,K,hJ,hK,hJ₂,hK₂,hJK,_⟩
  · exact hR
  · have hh := actualOrthogonalComplexEven 3 J hJ hJ₂
    exfalso
    obtain ⟨k,hk⟩ := hh
    omega
  · have hh := actualOrthogonalComplexEven 3 J hJ hJ₂
    exfalso
    obtain ⟨k,hk⟩ := hh
    omega

variable {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas 2 M I)
  {E : Type w} [TopologicalSpace E] [T2Space E] [SimplyConnectedSpace E]
  (p : E→M) (hp : IsCoveringMap p)
local notation "hLocal" => abstractCoveringLocalHomeomorph hp
local notation "B" => abstractPullbackFinslerAtlas A p hLocal

set_option maxHeartbeats 1000000 in
/-- The two-dimensional constant-curvature part of the general homogeneous
quotient corollary. Its compact universal covering, smooth model, no wind,
finite free deck group and local smooth quotient homogeneity are all
deduced from the genuine atlas, covering, curvature and homogeneity.
The external classical action classification is exactly the explicitly
named input used in the main sphere classification. -/
theorem optionalActualHomogeneousConstantTwoSphereQuotientClassification
    (hClass : ClassicalBillerLinearModelGoal.{w})
    (hH : AbstractAtlasHomogeneous A) (hK : AbstractAtlasConstantFlag A 1)
    (hSurj : Surjective p) (x₀ : M) (e₀ : E) :
    ∃ D : AbstractRoundAtlasDiffeomorphism B,
      let F := abstractActualRoundSphereMetric B D
      let Γ := abstractActualNormalizedDeckAction A p hp D
      let Λ := actualDeckMatrixSet Γ
      (∀ x y,OnSphere x→Tangent x y→F.F x y=roundLength y) ∧
      Γ.carrier.Finite ∧
      (∀ g∈Γ.carrier,g≠Homeomorph.refl (RoundSphereType 2)→∀ x,g x≠x) ∧
      ActualOrbitSmoothHomogeneous Γ F ∧
      (∃ Q : ActualSphereQuotient Γ≃ₜ M,∀ x : RoundSphereType 2,
        Q (actualOrbitProjection Γ x)=p (D.base.symm x)) ∧
      Λ.Finite ∧ MatrixSubgroup Λ ∧ CentralizerTransitive F Λ ∧
      (∀ U∈Λ,U=1∨U= -1) := by
  obtain ⟨C⟩ := abstractActualHomogeneousConstantFlagUniversalSphere A p hp
    (by decide : 2≤2) hH hK x₀ e₀
  letI := actualCoordinateSphereCompactSpace 2
  letI : CompactSpace E := isCompact_univ_iff.mp (by
    have hc : IsCompact (Set.range (C : RoundSphereType 2 → E)) := isCompact_range C.continuous
    rw [C.surjective.range_eq] at hc
    exact hc)
  obtain ⟨G⟩ := abstractHomogeneousCoverActualComplete A p
    (by decide : 1≤2) hH x₀ hp
  have hKB : AbstractAtlasConstantFlag B 1 :=
    abstractPullbackAtlasConstantFlag A p hLocal 1 hK
  have hE := abstractLocalPathBasisTransfer C
  obtain ⟨D,hHom,hP,hKS⟩ := optionalActualConstantBillerStandardPresentation A p hLocal
    hClass G (by decide : 2≤2) hKB hp hE hH C.symm
  let F := abstractActualRoundSphereMetric B D
  let Γ := abstractActualNormalizedDeckAction A p hp D
  let Λ := actualDeckMatrixSet Γ
  obtain ⟨W,b,hW,hb,hb0,hb1,hNav⟩ := actualStandardSphereConstantClassification
    2 (by decide) F hHom hP hKS
  have hzero := optionalTwoSphereNavigationWindZero W b hW hb hb0
  subst b
  have hRound := (actualNavigationZeroWind F W hW hb hNav).2
  have hT := optionalActualConstantCoverCentralizerTransitive A p hLocal G
    (by decide : 2≤2) hKB hp hE hH
  have hFin := abstractActualNormalizedDeckFinite A p hp D
  have hFree := abstractActualNormalizedDeckFree A p hp D
  have hSmooth := abstractActualNormalizedDeckSmooth A p hp D
  have hQHom := abstractActualNormalizedQuotientSmoothHomogeneous A p hp D
    (by decide : 2≤2) hT
  have hCW := actualHomogeneousNormalizedQuotientMatrixCW (by decide : 2≤2)
    Γ hFin hFree F W 0 hW hb (by norm_num) hb1 hNav hQHom
  have hSub := actualDeckMatrixSetSubgroup Γ
  have hIso := actualDeckMatrixSetIsometric Γ F hSmooth
  have hForms := abstractActualNormalizedDeckAlgebraForms (by decide : 2≤2)
    F W 0 hW hb (by norm_num) hb1 hNav Λ hSub hIso hCW
  have hCentral := actualHomogeneousNormalizedQuotientCentralizer
    (by decide : 2≤2) Γ hFin hFree F hSmooth W 0 hW hb
    (by norm_num) hb1 hNav hQHom
  exact ⟨D,hRound,hFin,hFree,hQHom,
    abstractActualNormalizedQuotientHomeomorph A p hp D hSurj,
    actualDeckMatrixSetFinite Γ hFin,hSub,hCentral,
    optionalTwoSphereRoundDeckAlgebra Λ W hForms⟩

#print axioms optionalActualConstantBillerStandardPresentation
#print axioms optionalActualConstantCoverCentralizerTransitive
#print axioms optionalTwoSphereNavigationWindZero
#print axioms optionalTwoSphereRoundDeckAlgebra
#print axioms optionalActualHomogeneousConstantTwoSphereQuotientClassification

end
end HomogeneousRanders
