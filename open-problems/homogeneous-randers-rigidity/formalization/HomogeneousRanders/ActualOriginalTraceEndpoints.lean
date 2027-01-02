import HomogeneousRanders.AbstractActualLiouvilleTraceCriterion
import HomogeneousRanders.ActualSphereClassicalBillerReduction
import HomogeneousRanders.ActualCanonicalTraceConsequences

/-! Original all-geodesics endpoint formulation. On an arbitrary
compact smooth atlas no complete flow is an additional premise.
The genuine normalized measure is the original contact wedge. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff BigOperators Interval ENNReal
universe u v

theorem abstractActualOriginalLiouvilleTrace {m : ℕ} (hm : 1≤m)
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] {I : Type v}
    (A : AbstractSmoothFinslerAtlas (m+1) M I) (fallback : AbstractManifoldUnitState A) (Ψ : M→M)
    (hEnd : ∀ γ : ℝ→AbstractManifoldUnitState A,AbstractAtlasGlobalUnitGeodesic A γ→
      abstractUnitStateBase A (γ Real.pi)=Ψ (abstractUnitStateBase A (γ 0)))
    (hNC : ∀ γ : ℝ→AbstractManifoldUnitState A,AbstractAtlasGlobalUnitGeodesic A γ→
      ∀ t,0<t→t<Real.pi→¬AbstractAtlasConjugateAt A γ t) :
    letI : MeasurableSpace (AbstractManifoldUnitState A) := borel _
    ∃ C : AbstractContactFiniteCharts A,
      let μ := abstractActualContactProbability A C fallback
      (∀ V : Set (AbstractManifoldUnitState A),MeasurableSet V→
        μ V=(abstractActualContactWedgeMass A C fallback univ)⁻¹*abstractActualContactWedgeMass A C fallback V) ∧
      (∫ z,abstractActualStateRicci A z ∂μ)≤(m:ℝ) ∧
      ((∫ z,abstractActualStateRicci A z ∂μ)=(m:ℝ)↔AbstractAtlasConstantFlag A 1) := by
  letI : MeasurableSpace (AbstractManifoldUnitState A) := borel _
  letI : BorelSpace (AbstractManifoldUnitState A) := ⟨rfl⟩
  obtain ⟨G⟩ := abstractActualCompactAtlasComplete A (by omega)
  have hH : ∀ y z : AbstractManifoldUnitState A,abstractUnitStateBase A y=abstractUnitStateBase A z→
      abstractUnitStateBase A (G.flow Real.pi y)=abstractUnitStateBase A (G.flow Real.pi z) := by
    intro y z hy
    rw [hEnd _ (abstractAtlasCompleteFlowGlobalGeodesic A G y),
      hEnd _ (abstractAtlasCompleteFlowGlobalGeodesic A G z),G.initial,G.initial,hy]
  obtain ⟨C,_,_,_,hLe,hEq⟩ := abstractActualLiouvilleTraceCriterion A G (by omega) fallback hH
    (fun z=>hNC _ (abstractAtlasCompleteFlowGlobalGeodesic A G z))
  exact ⟨C,abstractActualContactProbIsNormalizedWedge A C fallback,by simpa using hLe,by simpa using hEq⟩

theorem actualHomogeneousTraceNavigationFromBiller
    (hClass : ClassicalBillerLinearModelGoal.{0})
    {n : ℕ} (hn : 1<n) (F : SphereMetric (Fin (n+1)))
    (hH : Homogeneous F) (Ψ : SphereDiffeomorphism (Fin (n+1)))
    (hEnd : ∀ γ : ℝ→Vec (Fin (n+1)),UnitGeodesic n F γ→γ Real.pi=Ψ.f (γ 0))
    (hNC : ∀ γ : ℝ→Vec (Fin (n+1)),UnitGeodesic n F γ→
      ∀ t,0<t→t<Real.pi→¬ConjugateAt n F γ t)
    (hRic : ((n-1:ℕ):ℝ)≤∫ z,stateRicci F z ∂(actualContactProbability F)) :
    ∃ (φ : SphereDiffeomorphism (Fin (n+1))) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (b : ℝ),
      Skew A ∧ ConstantLength A b ∧ 0≤b ∧ b<1 ∧ NavigationSupport (pullbackNorm F φ) A :=
  actualHomogeneousTraceNavigationReduction (actualClassicalSphereActionReductionFromBiller hClass)
    hn F hH Ψ hEnd hNC hRic

end
end HomogeneousRanders
