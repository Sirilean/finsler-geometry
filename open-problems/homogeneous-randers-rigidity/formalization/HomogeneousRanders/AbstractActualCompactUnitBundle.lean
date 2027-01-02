import HomogeneousRanders.AbstractActualSmoothGroupOrbit

/-! The genuine unit tangent bundle of a compact abstract
Finsler manifold is compact. Over a compact coordinate patch
it is the continuous image of that compact base times a round
unit sphere via actual positive gauge normalization. A finite
cover by relatively compact coordinate patches proves the
global assertion. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)

set_option linter.unusedSectionVars false in
theorem abstractActualUnitBaseSurjective (hn : 1≤n) :
    Surjective (abstractUnitStateBase A) := by
  intro x
  obtain ⟨i,hi⟩ := A.cover x
  let q : (A.chart i).target := ⟨A.chart i x,(A.chart i).map_source hi⟩
  let u := Classical.choice (abstractGaugeUnitNonempty hn (abstractAtlasGauge A i q))
  exact ⟨abstractChartUnitState A i q u,(A.chart i).left_inv hi⟩

theorem abstractActualCompactUnitPatch
    (hn : 1≤n) (i : I) (Q : Set (Vec (Fin n))) (hQ : IsCompact Q)
    (hsub : Q⊆(A.chart i).target) :
    IsCompact ((abstractUnitStateBase A) ⁻¹' ((A.chart i).symm '' Q)) := by
  let V := Vec (Fin n)
  let S := Metric.sphere (0:V) 1
  let C : Set (AbstractChartPhase n) := Q×ˢS
  have hC : IsCompact C := hQ.prod (isCompact_sphere _ _)
  have hCS : C⊆abstractChartSlit A i := by
    intro z hz
    refine ⟨hsub hz.1,?_⟩
    intro h
    have he := hz.2
    simp [S,h] at he
  by_cases hM : Nonempty M
  · letI := hM
    let y := Classical.choice (inferInstance : Nonempty M)
    let u := Classical.choose (abstractActualUnitBaseSurjective A hn y)
    let f := abstractActualVariableNormalizedState A i u
    have hf : ContinuousOn f C := fun z hz=>(abstractActualVariableNormalizedStateSmooth A i u z (hCS hz)).1.continuousWithinAt
    have hEq : f '' C=(abstractUnitStateBase A) ⁻¹' ((A.chart i).symm '' Q) := by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact ⟨w.1,hw.1,(abstractActualVariableNormalizedStateCoordinate A i u w (hCS hw)).1.symm⟩
      · intro hz
        obtain ⟨q,hq,hbase⟩ := hz
        let p : (A.chart i).target := ⟨q,hsub hq⟩
        let v := abstractChartReadUnit A i p z hbase.symm
        have hv : v.val≠0 := by intro h;have he:=v.property;rw [h,(abstractAtlasGauge A i p).zeroN] at he;norm_num at he
        let w := ‖v.val‖⁻¹ • v.val
        have hw : w∈S := by
          rw [Metric.mem_sphere,dist_zero_right]
          dsimp [w]
          rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
        refine ⟨(q,w),⟨hq,hw⟩,?_⟩
        have hslit := hCS (show (q,w)∈C from ⟨hq,hw⟩)
        unfold f abstractActualVariableNormalizedState
        rw [dif_pos hslit]
        have h' := abstractGaugeNormalizeScale (abstractAtlasGauge A i p) v ‖v.val‖⁻¹
          (inv_pos.mpr (norm_pos_iff.mpr hv))
          ((abstractAtlasGauge A i p).positiveN w hslit.2)
        rw [h']
        exact abstractChartReadUnitReconstruct A i p z hbase.symm
    rw [←hEq]
    exact hC.image_of_continuousOn hf
  · have he : ((abstractUnitStateBase A) ⁻¹' ((A.chart i).symm '' Q))=∅ := by
      ext z
      exact False.elim (hM ⟨abstractUnitStateBase A z⟩)
    rw [he];exact isCompact_empty

theorem abstractActualCompactUnitBundle [CompactSpace M] (hn : 1≤n) :
    CompactSpace (AbstractManifoldUnitState A) := by
  classical
  have hLocal : ∀ x : M,∃ i : I,∃ r>0,∀ hx : x∈(A.chart i).source,
      Metric.closedBall (A.chart i x) r⊆(A.chart i).target := by
    intro x
    obtain ⟨i,hi⟩ := A.cover x
    obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp ((A.chart i).open_target.mem_nhds ((A.chart i).map_source hi))
    exact ⟨i,δ/2,by positivity,fun _ z hz=>hδsub (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (by linarith)))⟩
  have hLocal' : ∀ x : M,∃ i : I,∃ r>0,x∈(A.chart i).source ∧
      Metric.closedBall (A.chart i x) r⊆(A.chart i).target := by
    intro x
    obtain ⟨i,hi⟩ := A.cover x
    obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp ((A.chart i).open_target.mem_nhds ((A.chart i).map_source hi))
    exact ⟨i,δ/2,by positivity,hi,fun z hz=>hδsub (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (by linarith)))⟩
  choose i r hr hx hsub using hLocal'
  let U := fun x : M=>(A.chart (i x)).symm '' Metric.ball (A.chart (i x) x) (r x)
  let C := fun x : M=>(A.chart (i x)).symm '' Metric.closedBall (A.chart (i x) x) (r x)
  have hUo : ∀ x,IsOpen (U x) := fun x=>
    (A.chart (i x)).symm.isOpen_image_of_subset_source Metric.isOpen_ball
      (fun z hz=>hsub x (Metric.ball_subset_closedBall hz))
  have hUx : ∀ x,x∈U x := fun x=>⟨A.chart (i x) x,Metric.mem_ball_self (hr x),(A.chart (i x)).left_inv (hx x)⟩
  have hCover : (univ:Set M)⊆⋃ x,U x := fun x _=>mem_iUnion.mpr ⟨x,hUx x⟩
  obtain ⟨s,hs⟩ := (isCompact_univ : IsCompact (univ:Set M)).elim_finite_subcover U hUo hCover
  let D := fun x : M=>(abstractUnitStateBase A) ⁻¹' C x
  have hD : ∀ x,IsCompact (D x) := fun x=>abstractActualCompactUnitPatch A hn (i x) _
    (isCompact_closedBall _ _) (hsub x)
  have hAll : (univ:Set (AbstractManifoldUnitState A))=⋃ x∈s,D x := by
    ext z
    constructor
    · intro _
      obtain ⟨x,hxs,hxU⟩ := mem_iUnion₂.mp (hs (mem_univ (abstractUnitStateBase A z)))
      obtain ⟨q,hq,he⟩ := hxU
      exact mem_iUnion₂.mpr ⟨x,hxs,⟨q,Metric.ball_subset_closedBall hq,he⟩⟩
    · intro _;trivial
  exact ⟨hAll ▸ s.finite_toSet.isCompact_biUnion (fun x _=>hD x)⟩

end
end HomogeneousRanders
