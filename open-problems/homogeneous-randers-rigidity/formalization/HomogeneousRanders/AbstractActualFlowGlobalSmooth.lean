import HomogeneousRanders.AbstractActualFlowOneChartSmooth

/-! The genuine complete atlas geodesic flow is smooth jointly
in time and nonzero initial state, in actual smooth chart
coordinates. Local compact extensions are used at nonzero
states only; fixed-time composition propagates regularity and
the genuine group law then supplies arbitrary-time joint
smooth germs. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))

theorem abstractActualFlowUniformLocalSmooth (x : AbstractManifoldUnitState A) :
    ∃ U : Set (AbstractManifoldUnitState A),IsOpen U ∧ x∈U ∧
      ∃ ε : ℝ,0<ε ∧ ∀ y∈U,∀ t,|t|<ε→AbstractActualFlowSmoothAt A G t y := by
  obtain ⟨i,hi⟩ := A.cover (abstractUnitStateBase A x)
  let p := abstractStatePhaseCoordinates A i x
  obtain ⟨r,hr,ε,hε,F,hF,hEq⟩ := abstractActualFlowLocalSmoothFamily A G i p (abstractUnitStateSlit A i x hi)
  let U : Set (AbstractManifoldUnitState A) :=
    {y | abstractUnitStateBase A y∈(A.chart i).source ∧
      abstractStatePhaseCoordinates A i y∈Metric.ball p r}
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    filter_upwards [(abstractUnitStateBaseContinuous A).continuousAt.eventually
      ((A.chart i).open_source.mem_nhds hy.1),
      (abstractStatePhaseCoordinatesContinuousAt A i y hy.1).eventually (Metric.isOpen_ball.mem_nhds hy.2)] with z hz hzr
    exact ⟨hz,hzr⟩
  refine ⟨U,hU,⟨hi,Metric.mem_ball_self hr⟩,ε,hε,?_⟩
  intro y hy t ht
  have ht' := abs_lt.mp ht
  have he := hEq y hy.1 hy.2 t ht'
  apply abstractActualFlowOneChartSmooth A G i t y hy.1 he.1 (fun z=>F (z,t))
    ((hF.comp (contDiff_id.prodMk contDiff_const)).contDiffAt)
  filter_upwards [hU.mem_nhds hy] with z hz
  exact hEq z hz.1 hz.2 t ht'

theorem abstractActualFlowGlobalSmooth : ∀ t x,AbstractActualFlowSmoothAt A G t x :=
  abstractActualFlowGlobalSmoothPatching A G (abstractActualFlowUniformLocalSmooth A G)

theorem abstractActualJointTimeChartSmooth
    (s : ℝ) (x : AbstractManifoldUnitState A) (i j : I)
    (hi : abstractUnitStateBase A x∈(A.chart i).source)
    (hj : abstractUnitStateBase A (G.flow s x)∈(A.chart j).source) :
    ∃ H : AbstractChartPhase n×ℝ→AbstractChartPhase n,
      ContDiffAt ℝ ∞ H (abstractStatePhaseCoordinates A i x,s) ∧
      ∀ᶠ z : AbstractManifoldUnitState A×ℝ in nhds (x,s),
        abstractUnitStateBase A (G.flow z.2 z.1)∈(A.chart j).source ∧
        abstractStatePhaseCoordinates A j (G.flow z.2 z.1)=H (abstractStatePhaseCoordinates A i z.1,z.2) := by
  let y := G.flow s x
  let p := abstractStatePhaseCoordinates A j y
  have h := abstractActualFlowGlobalSmooth A G s x
  obtain ⟨F,hF,hFactual⟩ := h.2 i j hi hj
  obtain ⟨r,hr,ε,hε,K,hK,hKactual⟩ := abstractActualFlowLocalSmoothFamily A G j p
    (abstractUnitStateSlit A j y hj)
  let H := fun z : AbstractChartPhase n×ℝ=>K (F z.1,z.2-s)
  have hH : ContDiffAt ℝ ∞ H (abstractStatePhaseCoordinates A i x,s) :=
    hK.contDiffAt.comp _ ((hF.comp (f:=Prod.fst) (abstractStatePhaseCoordinates A i x,s) contDiffAt_fst).prodMk (contDiffAt_snd.sub contDiffAt_const))
  refine ⟨H,hH,?_⟩
  have hmap : ContinuousAt (fun z : AbstractManifoldUnitState A×ℝ=>G.flow s z.1) (x,s) :=
    h.1.comp continuous_fst.continuousAt
  have hnear : ∀ᶠ z : AbstractManifoldUnitState A×ℝ in nhds (x,s),
      abstractUnitStateBase A (G.flow s z.1)∈(A.chart j).source :=
    ((abstractUnitStateBaseContinuous A).continuousAt.comp hmap).eventually ((A.chart j).open_source.mem_nhds hj)
  have hball : ∀ᶠ z : AbstractManifoldUnitState A×ℝ in nhds (x,s),
      abstractStatePhaseCoordinates A j (G.flow s z.1)∈Metric.ball p r :=
    ((abstractStatePhaseCoordinatesContinuousAt A j y hj).comp (f:=fun z:AbstractManifoldUnitState A×ℝ=>G.flow s z.1) hmap).eventually
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have htime : ∀ᶠ z : AbstractManifoldUnitState A×ℝ in nhds (x,s),z.2-s∈Ioo (-ε) ε := by
    have hc : ContinuousAt (fun z:AbstractManifoldUnitState A×ℝ=>z.2-s) (x,s) := continuous_snd.continuousAt.sub continuousAt_const
    exact hc.eventually (isOpen_Ioo.mem_nhds (by simp [hε]))
  filter_upwards [hnear,hball,htime,continuous_fst.continuousAt.eventually hFactual] with z hz hzr hzt hf
  have he := hKactual (G.flow s z.1) hz hzr (z.2-s) hzt
  have hG : G.flow (z.2-s) (G.flow s z.1)=G.flow z.2 z.1 := by rw [←G.groupLaw,sub_add_cancel]
  rw [hG,hf] at he
  exact he

end
end HomogeneousRanders
