import HomogeneousRanders.AbstractActualFlowC1ShortChart

/-! The actual local Picard family in both time directions supplies
the uniform open-neighbourhood hypothesis of the initial C¹ patching
argument. Hence the complete actual manifold geodesic flow has
fixed-time C¹ initial dependence in genuine atlas coordinates. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))

theorem abstractActualFlowLocalNegativePicardFamily
    (i : I) (p : AbstractChartPhase n) (hp : p∈abstractChartSlit A i) :
    ∃ r>0,∃ ε>0,∃ F : AbstractChartPhase n→ℝ→AbstractChartPhase n,
      (∀ T∈Icc (-ε) 0,ContDiffOn ℝ 1 (fun y=>F y T) (Metric.ball p r)) ∧
      (∀ x : AbstractManifoldUnitState A,∀ _hx : abstractUnitStateBase A x∈(A.chart i).source,
        abstractStatePhaseCoordinates A i x∈Metric.ball p r→
        ∀ t∈Ioo (-ε) ε,
          abstractUnitStateBase A (G.flow t x)∈(A.chart i).source ∧
          abstractStatePhaseCoordinates A i (G.flow t x)=F (abstractStatePhaseCoordinates A i x) t) := by
  let f := abstractChartPhaseField A i
  have hf : ContDiffAt ℝ 1 (fun z=> -f z) p :=
    ((abstractChartPhaseFieldSmooth A i p hp).of_le (by simp)).neg
  obtain ⟨r,hr,ε,hε,Ψ,h0,hD,hS,hVar⟩ := abstractLocalC1ODEFlowInsideOpen
    (fun z=> -f z) p hf (abstractChartSlit A i) (abstractChartSlitOpen A i) hp
  let F := fun x t=>Ψ x (-t)
  have hFD : ∀ x∈Metric.ball p r,∀ t∈Icc (-ε) ε,
      HasDerivAt (F x) (f (F x t)) t := by
    intro x hx t ht
    have ht' : -t∈Icc (-ε) ε := ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have h := (hD x hx (-t) ht').scomp t ((hasDerivAt_id t).neg)
    simpa [F] using h
  have hFS : ∀ x∈Metric.ball p r,∀ t∈Icc (-ε) ε,F x t∈abstractChartSlit A i :=
    fun x hx t ht=>hS x hx (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
  refine ⟨r,hr,ε,hε,F,?_,?_⟩
  · intro T hT
    obtain ⟨J,hJ0,hJd,hJF,hC⟩ := hVar (-T) ⟨by linarith [hT.2],by linarith [hT.1]⟩
    exact hC
  · intro x hx hball
    exact abstractActualFlowLocalODEIdentification A G i ε hε
      (F (abstractStatePhaseCoordinates A i x)) (hFD _ hball) (hFS _ hball) x hx
      (by simpa [F] using h0 _ hball)

theorem abstractActualFlowUniformLocalC1 (x : AbstractManifoldUnitState A) :
    ∃ U : Set (AbstractManifoldUnitState A),IsOpen U ∧ x∈U ∧
      ∃ ε : ℝ,0<ε ∧ ∀ y∈U,∀ t,|t|<ε→AbstractActualFlowC1At A G t y := by
  obtain ⟨i,hi⟩ := A.cover (abstractUnitStateBase A x)
  let p := abstractStatePhaseCoordinates A i x
  have hp : p∈abstractChartSlit A i := abstractUnitStateSlit A i x hi
  obtain ⟨r,hr,ε,hε,F,hD,hFC,hF⟩ := abstractActualFlowLocalPicardFamily A G i p hp
  obtain ⟨s,hs,δ,hδ,H,hHC,hH⟩ := abstractActualFlowLocalNegativePicardFamily A G i p hp
  let U : Set (AbstractManifoldUnitState A) :=
    {y | abstractUnitStateBase A y∈(A.chart i).source ∧
      abstractStatePhaseCoordinates A i y∈Metric.ball p r ∧
      abstractStatePhaseCoordinates A i y∈Metric.ball p s}
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hc := abstractStatePhaseCoordinatesContinuousAt A i y hy.1
    filter_upwards [(abstractUnitStateBaseContinuous A).continuousAt.eventually
      ((A.chart i).open_source.mem_nhds hy.1),
      hc.eventually (Metric.isOpen_ball.mem_nhds hy.2.1),
      hc.eventually (Metric.isOpen_ball.mem_nhds hy.2.2)] with z hz hzr hzs
    exact ⟨hz,hzr,hzs⟩
  have hx : x∈U := ⟨hi,Metric.mem_ball_self hr,Metric.mem_ball_self hs⟩
  let d := min ε δ
  have hd : 0<d := lt_min hε hδ
  refine ⟨U,hU,hx,d,hd,?_⟩
  intro y hy t ht
  by_cases hsign : 0≤t
  · have ht' : |t|<ε := ht.trans_le (min_le_left _ _)
    have hti : t∈Ioo (-ε) ε := abs_lt.mp ht'
    have hEq := hF y hy.1 hy.2.1 t hti
    have hC := (hFC t ⟨hsign,hti.2.le⟩).contDiffAt (Metric.isOpen_ball.mem_nhds hy.2.1)
    apply abstractActualFlowOneChartC1 A G i t y hy.1 hEq.1 (fun w=>F w t) hC
    filter_upwards [hU.mem_nhds hy] with z hz
    exact hF z hz.1 hz.2.1 t hti
  · have ht' : |t|<δ := ht.trans_le (min_le_right _ _)
    have hti : t∈Ioo (-δ) δ := abs_lt.mp ht'
    have hEq := hH y hy.1 hy.2.2 t hti
    have hC := (hHC t ⟨hti.1.le,(le_of_not_ge hsign)⟩).contDiffAt (Metric.isOpen_ball.mem_nhds hy.2.2)
    apply abstractActualFlowOneChartC1 A G i t y hy.1 hEq.1 (fun w=>H w t) hC
    filter_upwards [hU.mem_nhds hy] with z hz
    exact hH z hz.1 hz.2.2 t hti

theorem abstractActualFlowGlobalC1 :
    ∀ t x,AbstractActualFlowC1At A G t x :=
  abstractActualFlowGlobalC1Patching A G (abstractActualFlowUniformLocalC1 A G)

end
end HomogeneousRanders
