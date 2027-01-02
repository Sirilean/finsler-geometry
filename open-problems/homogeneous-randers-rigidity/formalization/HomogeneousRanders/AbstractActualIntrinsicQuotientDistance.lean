import HomogeneousRanders.AbstractActualIntrinsicQuotientLength

/-! Equality of actual length-value sets, hence of intrinsic
distance. This is a path-by-path identification, not a declaration
that the original atlas distance is the quotient orbit infimum.
All partition endpoints are discarded only by their actual finite
measure-zero property. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff
universe u v w
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
  {E : Type w} [TopologicalSpace E] [T2Space E] [SimplyConnectedSpace E] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I) (p : E→M) (hp : IsCoveringMap p)
local notation "hLocal" => abstractCoveringLocalHomeomorph hp
local notation "B" => abstractPullbackFinslerAtlas A p hLocal
variable (D : AbstractRoundAtlasDiffeomorphism (abstractPullbackFinslerAtlas A p (abstractCoveringLocalHomeomorph hp)))
local notation "F" => abstractActualRoundSphereMetric B D
local notation "Γ" => abstractActualNormalizedDeckAction A p hp D
variable (Q : ActualSphereQuotient (abstractActualNormalizedDeckAction A p hp D)≃ₜ M)
  (hQ : ∀ x : RoundSphereType n,Q (actualOrbitProjection (abstractActualNormalizedDeckAction A p hp D) x)=p (D.base.symm x))

include hQ in
theorem abstractActualAtlasQuotientPathLengthEqual
    {x y : ActualSphereQuotient Γ} (c : AbstractAtlasPiecewisePath A (Q x) (Q y))
    (d : ActualQuotientChartCurve Γ x y)
    (hPath : ∀ t∈Icc (0:ℝ) 1,c.path.extend t=Q (d.path.extend t)) :
    abstractAtlasPathLength A c=actualQuotientCurveLength Γ d F := by
  classical
  unfold abstractAtlasPathLength actualQuotientCurveLength
  apply intervalIntegral.integral_congr_ae'
  · have hEnd : ∀ᵐ t : ℝ,t∉range d.partition := by
      rw [ae_iff]
      simpa using (Set.finite_range d.partition).measure_zero (μ:=volume)
    filter_upwards [hEnd] with t ht hI
    have ht1 : t≠1 := fun h=>ht ⟨Fin.last (d.count+1),by rw [d.partitionEnd,h]⟩
    obtain ⟨k,hk⟩ := actualQuotientPieceInteriorExists Γ d t
      ⟨hI.1,lt_of_le_of_ne hI.2 ht1⟩ ht
    let U := Icc (d.partition k.castSucc) (d.partition k.succ)
    have hU : U∈nhds t := mem_of_superset (Ioo_mem_nhds hk.1 hk.2) Ioo_subset_Icc_self
    have hSub : U⊆Icc (0:ℝ) 1 := fun r hr=>⟨(actualQuotientPartitionBounds d k.castSucc).1.trans hr.1,
      hr.2.trans (actualQuotientPartitionBounds d k.succ).2⟩
    let γ : ℝ→RoundSphereType n := fun r=>if h : OnSphere (d.rep k r) then ⟨d.rep k r,h⟩ else collapsedNorthPole n
    have hEq : (fun r=>(γ r).val)=ᶠ[nhds t] d.rep k := by
      filter_upwards [hU] with r hr
      unfold γ
      rw [dif_pos (d.repOnSphere k r hr)]
    have hD : DifferentiableAt ℝ (d.rep k) t := ((d.repSmooth k).contDiffAt hU).differentiableAt (by simp)
    have hγ : ContinuousAt γ t := by
      apply (IsInducing.subtypeVal.continuousAt_iff).mpr
      exact hD.continuousAt.congr_of_eventuallyEq hEq
    have hγD : DifferentiableAt ℝ (fun r=>(γ r).val) t :=
      (hD.hasFDerivAt.congr_of_eventuallyEq hEq).differentiableAt
    have hOver : ∀ᶠ r in nhds t,c.path.extend r=p (D.base.symm (γ r)) := by
      filter_upwards [hU] with r hr
      rw [hPath r (hSub hr)]
      have he : γ r=⟨d.rep k r,d.repOnSphere k r hr⟩ := by
        unfold γ
        rw [dif_pos (d.repOnSphere k r hr)]
      rw [he,←d.repOver k r hr,hQ]
    let i := Classical.choose (A.cover (c.path.extend t))
    have hi := Classical.choose_spec (A.cover (c.path.extend t))
    have h := abstractActualQuotientCurveSpeedLocal A p hp D γ c.path.extend t hγ hγD hOver i hi
    have hVal : (γ t).val=d.rep k t := hEq.eq_of_nhds
    have hDerEq : deriv (fun r=>(γ r).val) t=deriv (d.rep k) t := hEq.deriv_eq
    rw [hVal,hDerEq] at h
    rw [actualQuotientCurveSpeedPiece Γ d F k t hk]
    exact h.symm
  · exact Eventually.of_forall (fun t ht=>(by linarith [ht.1,ht.2] : False).elim)

theorem abstractActualAtlasPathUpLength [CompactSpace (RoundSphereType n)]
    {x y : ActualSphereQuotient Γ} (c : AbstractAtlasPiecewisePath A (Q x) (Q y)) :
    abstractAtlasPathLength A c=actualQuotientCurveLength Γ (abstractActualAtlasPathUp A p hp D Q hQ c) F := by
  apply abstractActualAtlasQuotientPathLengthEqual A p hp D Q hQ c
  intro t ht
  let k : Set.Icc (0:ℝ) 1 := ⟨t,ht⟩
  rw [c.path.extend_extends ht,(abstractActualAtlasPathUp A p hp D Q hQ c).path.extend_extends ht]
  change c.path k=Q (Q.symm (c.path k))
  rw [Q.apply_symm_apply]

theorem abstractActualQuotientPathDownLength [CompactSpace (RoundSphereType n)]
    {x y : ActualSphereQuotient Γ} (c : ActualQuotientChartCurve Γ x y) :
    abstractAtlasPathLength A (abstractActualQuotientPathDown A p hp D Q hQ c)=actualQuotientCurveLength Γ c F := by
  apply abstractActualAtlasQuotientPathLengthEqual A p hp D Q hQ _ c
  intro t ht
  rw [(abstractActualQuotientPathDown A p hp D Q hQ c).path.extend_extends ht,c.path.extend_extends ht]
  rfl

include hQ in
theorem abstractActualIntrinsicQuotientLengthValues [CompactSpace (RoundSphereType n)]
    (x y : ActualSphereQuotient Γ) :
    abstractAtlasLengthValues A (Q x) (Q y)=actualQuotientLengthValues Γ F x y := by
  ext a
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨abstractActualAtlasPathUp A p hp D Q hQ c,
      abstractActualAtlasPathUpLength A p hp D Q hQ c⟩
  · rintro ⟨c,rfl⟩
    exact ⟨abstractActualQuotientPathDown A p hp D Q hQ c,
      (abstractActualQuotientPathDownLength A p hp D Q hQ c).symm⟩

include hQ in
theorem abstractActualIntrinsicQuotientForwardDistance
    (hn : 1≤n) (x y : RoundSphereType n) :
    abstractAtlasForwardDistance A (p (D.base.symm x)) (p (D.base.symm y))=
      actualQuotientForwardDistance Γ (actualSphereForwardDistance F)
        (actualOrbitProjection Γ x) (actualOrbitProjection Γ y) := by
  letI := actualCoordinateSphereCompactSpace n
  rw [←hQ x,←hQ y]
  unfold abstractAtlasForwardDistance
  rw [abstractActualIntrinsicQuotientLengthValues A p hp D Q hQ]
  exact actualQuotientLengthDistanceOrbit Γ hn (abstractActualNormalizedDeckFinite A p hp D)
    (abstractActualNormalizedDeckFree A p hp D) F (abstractActualNormalizedDeckSmooth A p hp D) x y

end
end HomogeneousRanders
