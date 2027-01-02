import HomogeneousRanders.AbstractActualScalarCoverConjugacy
import HomogeneousRanders.AbstractActualHomogeneousScalarCommonTime
import HomogeneousRanders.AbstractActualPositiveScalarConjugacy

/-! The general positively scalar homogeneous manifold has a
genuine spherical universal covering. No constant-curvature
hypothesis enters: positivity constructs a first root, homogeneity
gives the same time, and the exact lifted scalar angle transfers
it to the actual covering atlas. -/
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

theorem abstractActualHomogeneousScalarUniversalCover
    (hn : 3≤n) (hK : AbstractAtlasScalarFlag A) (hH : AbstractAtlasHomogeneous A)
    (G : AbstractActualCompleteFlow (AbstractAtlasGeo A)) (z₀ : AbstractManifoldUnitState A)
    (T : ℝ) (hT : AbstractAtlasFirstConjugateAt A (fun r=>G.flow r z₀) T) (e₀ : E) :
    ∃ F : AbstractActualCompleteFlow (AbstractAtlasGeo B),
      (∀ z,AbstractAtlasFirstConjugateAt B (fun r=>F.flow r z) T) ∧
      Nonempty (RoundSphereType n ≃ₜ E) := by
  obtain ⟨F,hOver⟩ := abstractActualCoverFlowWithProjection A p hLocal hp G
  have hAll := abstractActualHomogeneousScalarCommonTime A G hn hK hH z₀ T hT
  have hFirst (z : AbstractManifoldUnitState B) :
      AbstractAtlasFirstConjugateAt B (fun r=>F.flow r z) T :=
    (abstractActualCoverScalarFirstConjugateIff A p hLocal G F hOver (by omega) hK z T).2
      (hAll (abstractCoverUnitDown A p hLocal z))
  obtain ⟨j,hj⟩ := (B).cover e₀
  let q : ((B).chart j).target := ⟨(B).chart j e₀,((B).chart j).map_source hj⟩
  let u := Classical.choice (abstractGaugeUnitNonempty (by omega : 1≤n) (abstractAtlasGauge B j q))
  exact ⟨F,hFirst,abstractActualCompleteScalarFlagSphere B F j q u hn
    (abstractPullbackAtlasScalarFlag A p hLocal hK) T (hFirst _)⟩

theorem abstractActualHomogeneousPositiveScalarUniversalCover
    (hn : 3≤n) (hK : AbstractAtlasScalarFlag A) (hH : AbstractAtlasHomogeneous A)
    (hPos : ∀ z,0<abstractActualStateScalar A z)
    (x₀ : M) (e₀ : E) :
    ∃ T>0,∃ F : AbstractActualCompleteFlow (AbstractAtlasGeo B),
      (∀ z,AbstractAtlasFirstConjugateAt B (fun r=>F.flow r z) T) ∧
      Nonempty (RoundSphereType n ≃ₜ E) := by
  obtain ⟨G⟩ := abstractAtlasHomogeneousComplete A (by omega : 1≤n) hH x₀
  obtain ⟨i,hi⟩ := A.cover x₀
  let q : (A.chart i).target := ⟨A.chart i x₀,(A.chart i).map_source hi⟩
  let u := Classical.choice (abstractGaugeUnitNonempty (by omega : 1≤n) (abstractAtlasGauge A i q))
  let z₀ := abstractChartUnitState A i q u
  obtain ⟨T,hTpos,hT⟩ := abstractActualHomogeneousPositiveScalarConjugacy A G (by omega) hK hH z₀ hPos
  obtain ⟨F,hFirst,hSphere⟩ := abstractActualHomogeneousScalarUniversalCover A p hp hn hK hH G z₀ T hT e₀
  exact ⟨T,hTpos,F,hFirst,hSphere⟩

end
end HomogeneousRanders
