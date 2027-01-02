import HomogeneousRanders.AbstractActualHaarOrbitSmoothing

/-! A true local chart coordinate map on a Hausdorff manifold
can be made a global continuous vector-valued map, agreeing
with the chart near the specified point. Its compact support
lies entirely in that chart. This lets Haar averaging use
globally defined continuous orbit measurements. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)

theorem abstractActualChartGlobalContinuousExtension (i : I) (x : M) (hx : x∈(A.chart i).source) :
    ∃ a : M→Vec (Fin n),Continuous a ∧ a=ᶠ[nhds x] A.chart i := by
  classical
  let q := A.chart i x
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp ((A.chart i).open_target.mem_nhds ((A.chart i).map_source hx))
  let r := R/3
  have hr : 0<r := by positivity
  let b : ContDiffBump q := ⟨r,2*r,hr,by linarith⟩
  let S := Metric.closedBall q (2*r)
  have hS : S⊆(A.chart i).target := fun z hz=>hsub (Metric.mem_ball.mpr
    ((Metric.mem_closedBall.mp hz).trans_lt (by dsimp [r];linarith)))
  let C := (A.chart i).symm '' S
  have hC : IsCompact C := (isCompact_closedBall _ _).image_of_continuousOn
    ((A.chart i).continuousOn_invFun.mono hS)
  have hCS : C⊆(A.chart i).source := by
    rintro y ⟨z,hz,rfl⟩
    exact (A.chart i).map_target (hS hz)
  let a := fun y : M=>if y∈(A.chart i).source then b (A.chart i y) • A.chart i y else 0
  have hz : ∀ y∉C,a y=0 := by
    intro y hy
    by_cases hs : y∈(A.chart i).source
    · have hnot : A.chart i y∉Metric.ball q (2*r) := by
        intro h
        exact hy ⟨A.chart i y,Metric.ball_subset_closedBall h,(A.chart i).left_inv hs⟩
      have hdist : 2*r ≤ dist (A.chart i y) q := le_of_not_gt (fun h => hnot (Metric.mem_ball.mpr h))
      have hb : b (A.chart i y)=0 := b.zero_of_le_dist hdist
      simp [a,hs,hb]
    · simp [a,hs]
  have ha : Continuous a := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases hs : y∈(A.chart i).source
    · have hc := ((A.chart i).continuousOn_toFun y hs).continuousAt ((A.chart i).open_source.mem_nhds hs)
      have hloc : Continuous (fun z : Vec (Fin n) => b z • z) :=
        b.continuous.smul continuous_id
      have h : ContinuousAt (fun z : M => b (A.chart i z) • A.chart i z) y :=
        hloc.continuousAt.comp' hc
      apply h.congr_of_eventuallyEq
      filter_upwards [(A.chart i).open_source.mem_nhds hs] with z hz'
      simp [a,hz']
    · have hy : y∉C := fun h=>hs (hCS h)
      apply (continuousAt_const : ContinuousAt (fun _ : M => (0 : Vec (Fin n))) y).congr_of_eventuallyEq
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hy] with z hz'
      exact hz z hz'
  refine ⟨a,ha,?_⟩
  have hc := ((A.chart i).continuousOn_toFun x hx).continuousAt ((A.chart i).open_source.mem_nhds hx)
  filter_upwards [(A.chart i).open_source.mem_nhds hx,
    hc.eventually_mem (Metric.ball_mem_nhds q hr)] with y hy hby
  have hby' : A.chart i y ∈ Metric.ball q r := hby
  have hb : b (A.chart i y) = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hby')
  simp only [a,if_pos hy,hb,one_smul]

end
end HomogeneousRanders
