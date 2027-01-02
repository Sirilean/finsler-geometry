import HomogeneousRanders.AbstractActualBillerLinearModel
import HomogeneousRanders.AbstractActualHomogeneousScalarUniversalCover
import HomogeneousRanders.AbstractUniversalSphereDeckQuotient

/-! Conditional integration with the genuine general-manifold group.
The single classical input concerns only compact connected effective
sphere actions; its use does not assume any metric classification. -/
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
local instance abstractScalarBillerClassificationLocalTopology : TopologicalSpace K := abstractActualIsometryTopology B
local notation "N" => abstractCoverProjectableIsometryGroup A p hLocal
local notation "V" => Vec (Fin (n+1))

private abbrev scalarBillerEndMonoid (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Monoid (E →L[ℝ] E) := inferInstance

local instance actualScalarBillerEndMonoid (m : ℕ) :
    Monoid (Vec (Fin (m+1)) →L[ℝ] Vec (Fin (m+1))) := scalarBillerEndMonoid (Vec (Fin (m+1)))

theorem actualLinearModelHomogeneous {S : Type*} [Group S]
    (φ : S→* (V→L[ℝ]V)ˣ) (F : SphereMetric (Fin (n+1)))
    (hSphere : ∀ g x,OnSphere x→OnSphere ((φ g).val x))
    (hInv : ∀ g x y,OnSphere x→Tangent x y→F.F ((φ g).val x) ((φ g).val y)=F.F x y)
    (hTrans : ∀ x y,OnSphere x→OnSphere y→∃ g,(φ g).val x=y) :
    Homogeneous F := by
  intro x z hx hz
  obtain ⟨g,hg⟩ := hTrans x z hx hz
  let D : SphereDiffeomorphism (Fin (n+1)) := {
    f := (φ g).val
    inv := (φ g⁻¹).val
    smoothF := (φ g).val.contDiff
    smoothInv := (φ g⁻¹).val.contDiff
    intoSphere := hSphere g
    invIntoSphere := hSphere g⁻¹
    leftInverse := fun x _=>by
      change ((φ g⁻¹).val*(φ g).val) x=x
      rw [←Units.val_mul,←map_mul,inv_mul_cancel,map_one];rfl
    rightInverse := fun x _=>by
      change ((φ g).val*(φ g⁻¹).val) x=x
      rw [←Units.val_mul,←map_mul,mul_inv_cancel,map_one];rfl }
  refine ⟨D,?_,hg⟩
  intro a b ha hb
  change F.F ((φ g).val a) (fderiv ℝ (φ g).val a b)=F.F a b
  rw [(φ g).val.fderiv]
  exact hInv g a b ha hb

theorem abstractActualScalarBillerStandardPresentation
    (hClass : ClassicalBillerLinearModelGoal.{w})
    (G : AbstractActualCompleteFlow (AbstractAtlasGeo B)) (hn : 3≤n)
    (hK : AbstractAtlasScalarFlag B) (T : ℝ) (hT : 0<T)
    (hAll : ∀ z : AbstractManifoldUnitState B,AbstractAtlasFirstConjugateAt B (fun r=>G.flow r z) T)
    (hp : IsCoveringMap p) (hE : ActualLocalPathBasis E) (hH : AbstractAtlasHomogeneous A)
    (C₀ : E≃ₜRoundSphereType n) :
    ∃ D : AbstractRoundAtlasDiffeomorphism B,
      let F := abstractActualRoundSphereMetric B D
      Homogeneous F ∧ ActualStandardSpherePresentation n F ∧ ScalarFlag n F := by
  letI := abstractScalarIsometryCompact B G hn hK T hT hAll
  letI := abstractScalarIsometryHausdorff B hn
  letI := abstractScalarIsometryTopologicalGroup B G hn hK T hT hAll
  letI := abstractScalarIsometrySecondCountable B G hn hK T hT hAll
  letI : CompactSpace N := isCompact_iff_compactSpace.mp
    (abstractScalarCoverProjectableGroupClosed A p hLocal G hn hK T hT hAll hp).isCompact
  letI : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology (N : Set K)
  letI := abstractScalarCoverProjectableGroupContinuousAction A p hLocal G hn hK T hT hAll
  let S := Subgroup.connectedComponentOfOne N
  letI : SecondCountableTopology S := TopologicalSpace.Subtype.secondCountableTopology (S : Set N)
  letI : ConnectedSpace S := actualConnectedGroup_connected
  letI : CompactSpace S := actualConnectedGroup_compact
  letI : ContinuousSMul S E := actualConnectedGroup_action_continuous
  have hTrans : ∀ x y : E,∃ g:S,g • x=y :=
    abstractScalarConnectedProjectableTransitive A p hLocal G hn hK T hT hAll hp hE hH
  letI := abstractActualConjugatedSphereAction (G:=S) C₀
  obtain ⟨I₀⟩ := abstractScalarCoverBillerInput A p hLocal G hn hK T hT hAll hp hE hH C₀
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
  obtain ⟨D,hD⟩ := abstractScalarTopologicalStandardModelUpgrade B G σ hσ φ hφContinuous hφFaithful
    hn hK T hT hAll μ C (fun g x=>by change C (g • x)=C (g • C.symm (C x));rw [C.symm_apply_apply])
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
    actualStandardLinearRange_metricPresentation F _ hInv hStandard,abstractActualRoundScalarFlag B D hK⟩

end
end HomogeneousRanders
