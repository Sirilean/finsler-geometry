import HomogeneousRanders.AbstractActualHomogeneousScalarQuotientClassification

/-! Positive-scalar and any-positive-conjugate-point corollaries
of the original general homogeneous quotient classification. -/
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

theorem abstractActualHomogeneousPositiveScalarQuotientClassification
    (hClass : ClassicalBillerLinearModelGoal.{w}) (hn : 3≤n)
    (hK : AbstractAtlasScalarFlag A) (hH : AbstractAtlasHomogeneous A) (hSurj : Surjective p)
    (hPos : ∀ z,0<abstractActualStateScalar A z) (x₀ : M) (e₀ : E) :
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
  obtain ⟨G⟩ := abstractAtlasHomogeneousComplete A (by omega : 1≤n) hH x₀
  obtain ⟨i,hi⟩ := A.cover x₀
  let q : (A.chart i).target := ⟨A.chart i x₀,(A.chart i).map_source hi⟩
  let u := Classical.choice (abstractGaugeUnitNonempty (by omega : 1≤n) (abstractAtlasGauge A i q))
  let z₀ := abstractChartUnitState A i q u
  obtain ⟨T,_,hT⟩ := abstractActualHomogeneousPositiveScalarConjugacy A G (by omega) hK hH z₀ hPos
  exact abstractActualHomogeneousScalarFirstQuotientClassification A p hp hClass hn hK hH hSurj G z₀ T hT e₀

theorem abstractActualHomogeneousSomeConjugateQuotientClassification
    (hClass : ClassicalBillerLinearModelGoal.{w}) (hn : 3≤n)
    (hK : AbstractAtlasScalarFlag A) (hH : AbstractAtlasHomogeneous A) (hSurj : Surjective p)
    (G : AbstractActualCompleteFlow (AbstractAtlasGeo A)) (z₀ : AbstractManifoldUnitState A)
    (t : ℝ) (ht : 0<t) (hConj : AbstractAtlasConjugateAt A (fun r=>G.flow r z₀) t) (e₀ : E) :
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
  obtain ⟨f,fp,g,gp,hf0,hfp0,hg0,hgp0,hf,hfp,hg,hgp,hW,hIff⟩ :=
    abstractActualScalarConjugateIff A G (by omega) hK z₀
  obtain ⟨T,hT,hgT,hNo⟩ := actualFirstPositiveScalarZero g gp hg hg0 hgp0 t ht ((hIff t).mp hConj)
  have hFirst : AbstractAtlasFirstConjugateAt A (fun r=>G.flow r z₀) T :=
    ⟨hT,(hIff T).mpr hgT,fun r hr hrT hc=>hNo r hr hrT ((hIff r).mp hc)⟩
  exact abstractActualHomogeneousScalarFirstQuotientClassification A p hp hClass hn hK hH hSurj G z₀ T hFirst e₀

end
end HomogeneousRanders
