import HomogeneousRanders.AbstractCoverAtlasCompleteFlow

/-! Local-to-global initial C¹ dependence for the actual general
atlas flow. Fixed-time coordinate maps are extended ambiently
in a chart (the unit states need not be open in phase space).
Composition and the open-near-zero time property prove global
fixed-time C¹ regularity by a connected-time argument. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))

def abstractStatePhaseCoordinates (i : I) (z : AbstractManifoldUnitState A) :
    AbstractChartPhase n := (abstractStatePosition A i z,abstractStateVelocity A i z)

def AbstractActualFlowC1At (t : ℝ) (x : AbstractManifoldUnitState A) : Prop :=
  ContinuousAt (G.flow t) x ∧
  ∀ i j,abstractUnitStateBase A x∈(A.chart i).source→
    abstractUnitStateBase A (G.flow t x)∈(A.chart j).source→
    ∃ F : AbstractChartPhase n→AbstractChartPhase n,
      ContDiffAt ℝ 1 F (abstractStatePhaseCoordinates A i x) ∧
      (fun y=>abstractStatePhaseCoordinates A j (G.flow t y))=ᶠ[nhds x]
        (fun y=>F (abstractStatePhaseCoordinates A i y))

theorem abstractActualFlowC1AtZero (x : AbstractManifoldUnitState A) :
    AbstractActualFlowC1At A G 0 x := by
  have h0 : G.flow 0=id := funext G.initial
  unfold AbstractActualFlowC1At
  rw [h0]
  refine ⟨continuousAt_id,?_⟩
  intro i j hi hj
  let a := abstractChartTransition A i j
  let F : AbstractChartPhase n→AbstractChartPhase n := fun z=>(a z.1,fderiv ℝ a z.1 z.2)
  let q := abstractStatePosition A i x
  have hq : q∈(A.chart i).target := (A.chart i).map_source hi
  have hb : (A.chart i).symm q=abstractUnitStateBase A x := (A.chart i).left_inv hi
  have ha := A.transitionSmooth i j q hq (by rwa [hb])
  have htr : ContDiffAt ℝ ∞ a (abstractStatePhaseCoordinates A i x).1 := ha
  have hF : ContDiffAt ℝ ∞ F (abstractStatePhaseCoordinates A i x) :=
    (htr.comp (f:=Prod.fst) (abstractStatePhaseCoordinates A i x) contDiffAt_fst).prodMk
      (((htr.fderiv_right (m:=∞) (by simp)).comp (f:=Prod.fst) (abstractStatePhaseCoordinates A i x) contDiffAt_fst).clm_apply contDiffAt_snd)
  refine ⟨F,hF.of_le (WithTop.coe_le_coe.mpr (le_top : (1:ℕ∞) ≤ ⊤)),?_⟩
  have hi' : ∀ᶠ y in nhds x,abstractUnitStateBase A y∈(A.chart i).source :=
    (abstractUnitStateBaseContinuous A).continuousAt.eventually ((A.chart i).open_source.mem_nhds hi)
  have hj' : ∀ᶠ y in nhds x,abstractUnitStateBase A y∈(A.chart j).source :=
    (abstractUnitStateBaseContinuous A).continuousAt.eventually ((A.chart j).open_source.mem_nhds hj)
  filter_upwards [hi',hj'] with y hyi hyj
  apply Prod.ext
  · change A.chart j (abstractUnitStateBase A y)=
      A.chart j ((A.chart i).symm (A.chart i (abstractUnitStateBase A y)))
    rw [(A.chart i).left_inv hyi]
  · exact abstractTangentCoordinateTransition A y.val i j hyi hyj

theorem abstractActualFlowC1AtAdd (s t : ℝ) (x : AbstractManifoldUnitState A)
    (hs : AbstractActualFlowC1At A G s x)
    (ht : AbstractActualFlowC1At A G t (G.flow s x)) :
    AbstractActualFlowC1At A G (t+s) x := by
  have _hausdorff : T2Space M := inferInstance
  have he : G.flow (t+s)=G.flow t ∘ G.flow s := funext (G.groupLaw t s)
  unfold AbstractActualFlowC1At
  rw [he]
  refine ⟨ht.1.comp hs.1,?_⟩
  intro i k hi hk
  obtain ⟨j,hj⟩ := A.cover (abstractUnitStateBase A (G.flow s x))
  obtain ⟨F,hF,hFactual⟩ := hs.2 i j hi hj
  obtain ⟨H,hH,hHactual⟩ := ht.2 j k hj hk
  have hbase : F (abstractStatePhaseCoordinates A i x)=abstractStatePhaseCoordinates A j (G.flow s x) :=
    hFactual.eq_of_nhds.symm
  refine ⟨H∘F,?_ ,?_⟩
  · rw [←hbase] at hH
    exact hH.comp _ hF
  · have hnear := hs.1.eventually hHactual
    filter_upwards [hnear,hFactual] with y hy hFy
    change abstractStatePhaseCoordinates A k (G.flow t (G.flow s y))=H (F (abstractStatePhaseCoordinates A i y))
    rw [hy,hFy]

/-- The local property is uniform on a genuine open neighbourhood,
as supplied by one coordinate Picard family. Its time radius may
vary from point to point. No global Lipschitz or compact manifold
premise is used to propagate it to an arbitrary finite time. -/
theorem abstractActualFlowGlobalC1Patching
    (hLocal : ∀ x,∃ U : Set (AbstractManifoldUnitState A),IsOpen U ∧ x∈U ∧
      ∃ ε : ℝ,0<ε ∧ ∀ y∈U,∀ t,|t|<ε→AbstractActualFlowC1At A G t y) :
    ∀ t x,AbstractActualFlowC1At A G t x := by
  intro t x
  let S : Set ℝ := {r | AbstractActualFlowC1At A G r x}
  have h0 : (0:ℝ)∈S := abstractActualFlowC1AtZero A G x
  have hO : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    obtain ⟨U,hU,hx,ε,hε,hprop⟩ := hLocal (G.flow s x)
    filter_upwards [Metric.ball_mem_nhds s hε] with r hr
    have hsmall : |r-s|<ε := by simpa [Metric.mem_ball,Real.dist_eq] using hr
    have h := abstractActualFlowC1AtAdd A G s (r-s) x hs (hprop _ hx _ hsmall)
    have he : r-s+s=r := sub_add_cancel r s
    exact he ▸ h
  have hComp : IsOpen Sᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    obtain ⟨U,hU,hx,ε,hε,hprop⟩ := hLocal (G.flow s x)
    have hnear : ∀ᶠ r in nhds s,G.flow r x∈U :=
      (abstractAtlasCompleteFlowContinuous A G x).continuousAt.eventually (hU.mem_nhds hx)
    filter_upwards [hnear,Metric.ball_mem_nhds s hε] with r hr hrε
    intro hR
    have hsmall : |s-r|<ε := by
      have he : |r-s|<ε := by simpa [Metric.mem_ball,Real.dist_eq] using hrε
      simpa only [abs_sub_comm] using he
    have h := abstractActualFlowC1AtAdd A G r (s-r) x hR (hprop _ hr _ hsmall)
    exact hs ((sub_add_cancel s r) ▸ h)
  have he : S=univ := IsClopen.eq_univ ⟨by simpa using hComp.isClosed_compl,hO⟩ ⟨0,h0⟩
  have ht : t∈S := by rw [he];trivial
  exact ht

end
end HomogeneousRanders
