import HomogeneousRanders.AbstractActualIntrinsicQuotientDistance

/-! Exact positive normalization of the original intrinsic distance.
The normalized sphere norm is s times the transported original
norm. Every genuine quotient path length and its infimum scale
by s; thus the original atlas distance is the normalized orbit
distance divided by s. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff
variable {n : ℕ} (Γ : ActualHomeomorphGroup (RoundSphereType n))

theorem actualQuotientPathLengthMetricScale
    (F : SphereMetric (Fin (n+1))) (s : ℝ) (hs : 0<s)
    {q r : ActualSphereQuotient Γ} (c : ActualQuotientChartCurve Γ q r) :
    actualQuotientCurveLength Γ c (actualScaledSphereMetric F s hs)=s*actualQuotientCurveLength Γ c F := by
  have he : actualQuotientCurveSpeed Γ c (actualScaledSphereMetric F s hs)=
      fun t=>s*actualQuotientCurveSpeed Γ c F t := by
    funext t
    unfold actualQuotientCurveSpeed
    split
    · rfl
    · simp
  unfold actualQuotientCurveLength
  rw [he,intervalIntegral.integral_const_mul]

theorem actualQuotientMetricDistanceScale [CompactSpace (RoundSphereType n)]
    (hn : 1≤n) (hfin : Γ.carrier.Finite)
    (hfree : ∀ g∈Γ.carrier,g≠Homeomorph.refl (RoundSphereType n)→∀ x,g x≠x)
    (F : SphereMetric (Fin (n+1))) (hSmooth : ActualSmoothSphereAction F Γ)
    (s : ℝ) (hs : 0<s) (q r : ActualSphereQuotient Γ) :
    actualQuotientLengthDistance Γ (actualScaledSphereMetric F s hs) q r=
      s*actualQuotientLengthDistance Γ F q r := by
  let F' := actualScaledSphereMetric F s hs
  have hSmooth' : ActualSmoothSphereAction F' Γ := by
    intro g hg
    obtain ⟨D,hD,hrep⟩ := hSmooth g hg
    exact ⟨D,(actualMetricIsometryScaleIff F s hs D).2 hD,hrep⟩
  let A := actualQuotientLengthValues Γ F q r
  let C := actualQuotientLengthValues Γ F' q r
  have hA : BddBelow A := ⟨0,actualQuotientLengthValuesNonnegative Γ hfin hfree F hSmooth q r⟩
  have hC : BddBelow C := ⟨0,actualQuotientLengthValuesNonnegative Γ hfin hfree F' hSmooth' q r⟩
  have hANE : A.Nonempty := actualQuotientLengthValuesNonempty Γ hn F q r
  have hCNE : C.Nonempty := actualQuotientLengthValuesNonempty Γ hn F' q r
  change sInf C=s*sInf A
  apply le_antisymm
  · have h : sInf C/s≤sInf A := by
      apply le_csInf hANE
      rintro a ⟨l,rfl⟩
      have hm : s*actualQuotientCurveLength Γ l F∈C :=
        ⟨l,(actualQuotientPathLengthMetricScale Γ F s hs l).symm⟩
      apply (div_le_iff₀ hs).2
      simpa [mul_comm] using csInf_le hC hm
    have hh := (div_le_iff₀ hs).1 h
    simpa [mul_comm] using hh
  · apply le_csInf hCNE
    rintro c ⟨l,rfl⟩
    rw [actualQuotientPathLengthMetricScale Γ F s hs l]
    exact mul_le_mul_of_nonneg_left (csInf_le hA ⟨l,rfl⟩) hs.le

universe u v w
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {E : Type w} [TopologicalSpace E] [T2Space E] [SimplyConnectedSpace E] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I) (p : E→M) (hp : IsCoveringMap p)
local notation "hLocal" => abstractCoveringLocalHomeomorph hp
local notation "B" => abstractPullbackFinslerAtlas A p hLocal
variable (D : AbstractRoundAtlasDiffeomorphism (abstractPullbackFinslerAtlas A p (abstractCoveringLocalHomeomorph hp)))
local notation "S" => abstractActualRoundSphereMetric B D
local notation "Λ" => abstractActualNormalizedDeckAction A p hp D
variable (Q : ActualSphereQuotient (abstractActualNormalizedDeckAction A p hp D)≃ₜ M)
  (hQ : ∀ x : RoundSphereType n,Q (actualOrbitProjection (abstractActualNormalizedDeckAction A p hp D) x)=p (D.base.symm x))

include hQ in
theorem abstractActualNormalizedIntrinsicDistance
    (hn : 1≤n) (s : ℝ) (hs : 0<s) (x y : RoundSphereType n) :
    let F := actualScaledSphereMetric S s hs
    s*abstractAtlasForwardDistance A (p (D.base.symm x)) (p (D.base.symm y))=
      actualQuotientForwardDistance Λ (actualSphereForwardDistance F)
        (actualOrbitProjection Λ x) (actualOrbitProjection Λ y) := by
  dsimp
  letI := actualCoordinateSphereCompactSpace n
  have hfin := abstractActualNormalizedDeckFinite A p hp D
  have hfree := abstractActualNormalizedDeckFree A p hp D
  have hSmooth := abstractActualNormalizedDeckSmooth A p hp D
  have hSmooth' := abstractActualNormalizedScaledDeckSmooth A p hp D s hs
  rw [←actualQuotientLengthDistanceOrbit Λ hn hfin hfree _ hSmooth',
    actualQuotientMetricDistanceScale Λ hn hfin hfree S hSmooth s hs]
  congr 1
  rw [←hQ x,←hQ y]
  unfold abstractAtlasForwardDistance actualQuotientLengthDistance
  rw [abstractActualIntrinsicQuotientLengthValues A p hp D Q hQ]

end
end HomogeneousRanders
