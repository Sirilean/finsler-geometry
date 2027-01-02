import HomogeneousRanders.AbstractActualNormalizedScalarQuotient

/-! The actual general-manifold normalized quotient classification,
with the classical Biller linear-model theorem left as the named
mathematical input. The finite deck group is genuinely constructed,
and its round or nonzero-wind scalar algebra is exactly the one
proved in the independent CW classification. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v w
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
  {E : Type w} [TopologicalSpace E] [T2Space E] [SimplyConnectedSpace E] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I) (p : E→M) (hp : IsCoveringMap p)
local notation "hLocal" => abstractCoveringLocalHomeomorph hp
local notation "B" => abstractPullbackFinslerAtlas A p hLocal

def AbstractNormalizedDeckAlgebraForms (Γ : Set (CWMatrix n)) (W : CWMatrix n) (b : ℝ) : Prop :=
  (0<b→∀ U∈Γ,∃ a c : ℝ,a^2+c^2=1 ∧ U=a • 1+(c/b) • W) ∧
  (b=0→(∀ U∈Γ,U=1∨U= -1) ∨
    (∃ J : CWMatrix n,Skew J ∧ J*J= -1 ∧
      ∀ U∈Γ,∃ a c : ℝ,a^2+c^2=1 ∧ U=a • 1+c • J) ∨
    (∃ J K : CWMatrix n,Skew J ∧ Skew K ∧ J*J= -1 ∧ K*K= -1 ∧ J*K= -(K*J) ∧
      ∀ U∈Γ,∃ a b c d : ℝ,a^2+b^2+c^2+d^2=1 ∧ U=a • 1+b • J+c • K+d • (J*K)))

set_option linter.unusedVariables false in
theorem abstractActualNormalizedDeckAlgebraForms
    (hn : 2≤n) (F : SphereMetric (Fin (n+1))) (W : CWMatrix n) (b : ℝ)
    (hW : Skew W) (hb : ConstantLength W b) (hb0 : 0≤b) (hb1 : b<1) (hNav : NavigationSupport F.F W)
    (Γ : Set (CWMatrix n)) (hΓ : MatrixSubgroup Γ) (hIso : MatrixGroupIsometric F Γ)
    (hCW : ∀ U∈Γ,MatrixCW F U) : AbstractNormalizedDeckAlgebraForms Γ W b := by
  refine ⟨fun hpos=>actualNonzeroWindCW n (by omega) F W b hW hb hpos hb1 hNav Γ hΓ hIso hCW,?_⟩
  intro hzero
  have hb' : ConstantLength W 0 := by rwa [hzero] at hb
  have hF := (actualNavigationZeroWind F W hW hb' hNav).2
  have hroundCW (V : CWMatrix n) (hV : V∈Γ) :
      ∃ d : ℝ,∀ z,OnSphere z→dot z (ambientAct V z)=d := by
    obtain ⟨d,hd⟩ := hCW V hV
    refine ⟨Real.cos d,?_⟩
    intro z hz
    have hVz : OnSphere (ambientAct V z) := (actualOrthogonalMatrixDot V (hΓ.2.1 V hV) z z).trans hz
    have h := hd z hz
    rw [actualRoundNormDistance F hF z (ambientAct V z) hz hVz,
      actualRoundForwardDistance (by omega : 1≤n) z (ambientAct V z) hz hVz] at h
    have hc := congrArg Real.cos h
    have hbnd := actualRoundUnitDotBounds z (ambientAct V z) hz hVz
    rwa [Real.cos_arccos hbnd.1 hbnd.2] at hc
  exact actualRoundCWAlgebra n (by omega) Γ hΓ hroundCW

theorem abstractActualHomogeneousScalarFirstQuotientClassification
    (hClass : ClassicalBillerLinearModelGoal.{w}) (hn : 3≤n)
    (hK : AbstractAtlasScalarFlag A) (hH : AbstractAtlasHomogeneous A) (hSurj : Surjective p)
    (G : AbstractActualCompleteFlow (AbstractAtlasGeo A)) (z₀ : AbstractManifoldUnitState A)
    (T : ℝ) (hT : AbstractAtlasFirstConjugateAt A (fun r=>G.flow r z₀) T) (e₀ : E) :
    ∃ (D : AbstractRoundAtlasDiffeomorphism B) (s : ℝ) (hs : 0<s) (b : ℝ) (W : CWMatrix n),
      let S := abstractActualRoundSphereMetric B D
      let F := actualScaledSphereMetric S s hs
      let Γ := abstractActualNormalizedDeckAction A p hp D
      let Λ := actualDeckMatrixSet Γ
      AbstractAtlasConstantFlag A (s^2) ∧ Skew W ∧ ConstantLength W b ∧ 0≤b ∧ b<1 ∧
      NavigationSupport F.F W ∧ Γ.carrier.Finite ∧
      (∀ g∈Γ.carrier,g≠Homeomorph.refl (RoundSphereType n)→∀ x,g x≠x) ∧
      ActualOrbitSmoothHomogeneous Γ F ∧
      (∃ Q : ActualSphereQuotient Γ≃ₜ M,∀ x : RoundSphereType n,Q (actualOrbitProjection Γ x)=p (D.base.symm x)) ∧
      Λ.Finite ∧ MatrixSubgroup Λ ∧ CentralizerTransitive F Λ ∧ AbstractNormalizedDeckAlgebraForms Λ W b := by
  obtain ⟨D,s,b,W,hs,hConst,hW,hb,hb0,hb1,hSup⟩ :=
    abstractActualScalarFirstConjugateClassification A p hp hClass hn hK hH hSurj G z₀ T hT e₀
  obtain ⟨G',hAll,⟨C⟩⟩ := abstractActualHomogeneousScalarUniversalCover A p hp hn hK hH G z₀ T hT e₀
  letI := actualCoordinateSphereCompactSpace n
  letI : CompactSpace E := ⟨by
    rw [←C.surjective.range_eq]
    exact isCompact_range C.continuous⟩
  have hCentral := abstractActualScalarCoverCentralizerTransitive A p hp G' hn
    (abstractPullbackAtlasScalarFlag A p hLocal hK) T hT.1 hAll (abstractLocalPathBasisTransfer C) hH
  obtain ⟨hNav,hHom,hFinite,hSub,hCW,hC⟩ :=
    abstractActualNormalizedScalarDeckClassification A p hp D s hs (by omega) hCentral W b hW hb hb0 hb1 hSup
  let S := abstractActualRoundSphereMetric B D
  let F := actualScaledSphereMetric S s hs
  let Γ := abstractActualNormalizedDeckAction A p hp D
  let Λ := actualDeckMatrixSet Γ
  have hSmooth := abstractActualNormalizedScaledDeckSmooth A p hp D s hs
  have hIso := actualDeckMatrixSetIsometric Γ F hSmooth
  have hForms := abstractActualNormalizedDeckAlgebraForms (by omega : 2≤n) F W b hW hb hb0 hb1 hNav Λ hSub hIso hCW
  exact ⟨D,s,hs,b,W,hConst,hW,hb,hb0,hb1,hNav,
    abstractActualNormalizedDeckFinite A p hp D,abstractActualNormalizedDeckFree A p hp D,hHom,
    abstractActualNormalizedQuotientHomeomorph A p hp D hSurj,hFinite,hSub,hC,hForms⟩

end
end HomogeneousRanders
