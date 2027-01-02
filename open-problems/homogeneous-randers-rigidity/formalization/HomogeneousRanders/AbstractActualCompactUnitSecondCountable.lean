import HomogeneousRanders.AbstractActualContactWedgeProbability

/-! A compact genuine atlas has a second-countable actual unit
bundle. A finite collection of compact chart patches defines
continuous coordinate cutoffs supported strictly within the
charts. The combined weighted position/velocity coordinates
separate the original quotient tangent states; compactness
makes this map a topological embedding into finite-dimensional
Euclidean product space. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
local notation "U" => AbstractManifoldUnitState A

theorem abstractActualUnitBundleHausdorff : T2Space U := by
  letI := abstractTangentHausdorff A
  infer_instance

variable (C : AbstractContactFiniteCharts A)
local notation "V" => Vec (Fin n)
local notation "K" => ℝ×(V×V)

def abstractActualUnitChartCutoff (k : Fin C.count) (z : U) : K := by
  classical
  exact if _h : abstractUnitStateBase A z∈(A.chart (C.index k)).source then
    let q := abstractStatePosition A (C.index k) z
    let v := abstractStateVelocity A (C.index k) z
    let c := max 0 (C.radius k-‖q-C.center k‖)
    (c,c • q,c • v)
  else 0

set_option linter.unusedSectionVars false in
theorem abstractActualUnitChartCutoffZero (k : Fin C.count) (z : U)
    (hz : abstractUnitStateBase A z∉abstractContactBaseCompact A C k) :
    abstractActualUnitChartCutoff A C k z=0 := by
  unfold abstractActualUnitChartCutoff
  split
  · rename_i h
    have hq : abstractStatePosition A (C.index k) z∉Metric.closedBall (C.center k) (C.radius k) := by
      intro hq
      apply hz
      exact ⟨abstractStatePosition A (C.index k) z,hq,(A.chart (C.index k)).left_inv h⟩
    have hNorm : C.radius k≤‖abstractStatePosition A (C.index k) z-C.center k‖ := by
      have h := not_le.mp (fun H=>hq (by simpa [Metric.mem_closedBall,dist_eq_norm] using H))
      exact h.le
    dsimp only
    rw [max_eq_left (sub_nonpos.mpr hNorm),zero_smul,zero_smul]
    rfl
  · rfl

theorem abstractActualUnitChartCutoffContinuous (k : Fin C.count) :
    Continuous (abstractActualUnitChartCutoff A C k) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : abstractUnitStateBase A z∈abstractContactBaseCompact A C k
  · have hi : abstractUnitStateBase A z∈(A.chart (C.index k)).source := by
      obtain ⟨q,hq,he⟩ := hz
      rw [←he]
      exact (A.chart (C.index k)).map_target (C.closedInside k hq)
    let q := abstractStatePosition A (C.index k)
    let v := abstractStateVelocity A (C.index k)
    let c := fun z : U=>max 0 (C.radius k-‖q z-C.center k‖)
    have hPhase := abstractStatePhaseCoordinatesContinuousAt A (C.index k) z hi
    have hc : ContinuousAt c z :=
      continuous_const.continuousAt.max
        (continuous_const.continuousAt.sub (hPhase.fst.sub continuous_const.continuousAt).norm)
    have hF : ContinuousAt (fun z=>(c z,c z • q z,c z • v z)) z :=
      hc.prodMk ((hc.smul hPhase.fst).prodMk (hc.smul hPhase.snd))
    apply hF.congr_of_eventuallyEq
    filter_upwards [(abstractUnitStateBaseContinuous A).continuousAt.eventually
      ((A.chart (C.index k)).open_source.mem_nhds hi)] with x hx
    change abstractUnitStateBase A x∈(A.chart (C.index k)).source at hx
    unfold abstractActualUnitChartCutoff
    rw [dif_pos hx]
  · have hNear := (abstractUnitStateBaseContinuous A).continuousAt.eventually
      ((abstractContactBaseCompact_isCompact A C k).isClosed.isOpen_compl.mem_nhds hz)
    apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [hNear] with x hx
    exact abstractActualUnitChartCutoffZero A C k x hx

theorem abstractActualUnitChartCutoffPositive (k : Fin C.count) (z : U)
    (hz : abstractUnitStateBase A z∈abstractContactBaseOpen A C k) :
    0<(abstractActualUnitChartCutoff A C k z).1 := by
  have hi := abstractContactBaseOpen_subset A C k hz
  obtain ⟨q,hq,he⟩ := hz
  unfold abstractActualUnitChartCutoff
  rw [dif_pos hi]
  have hNorm : ‖q-C.center k‖<C.radius k := by simpa [Metric.mem_ball,dist_eq_norm] using hq
  have hq' : abstractStatePosition A (C.index k) z=q := by
    change A.chart (C.index k) (abstractUnitStateBase A z)=q
    rw [←he,(A.chart (C.index k)).right_inv (C.closedInside k (Metric.ball_subset_closedBall hq))]
  dsimp only
  rw [hq',max_eq_right (sub_nonneg.mpr hNorm.le)]
  exact sub_pos.mpr hNorm

theorem abstractActualUnitFiniteCutoffInjective :
    Injective (fun z : U=>fun k : Fin C.count=>abstractActualUnitChartCutoff A C k z) := by
  intro z w he
  obtain ⟨k,hk⟩ := C.covers (abstractUnitStateBase A z)
  have hp := abstractActualUnitChartCutoffPositive A C k z hk
  have hEq : abstractActualUnitChartCutoff A C k z=abstractActualUnitChartCutoff A C k w := congrFun he k
  have hz := abstractContactBaseOpen_subset A C k hk
  have hw : abstractUnitStateBase A w∈(A.chart (C.index k)).source := by
    by_contra hn
    rw [hEq,abstractActualUnitChartCutoff,dif_neg hn,Prod.fst_zero] at hp
    exact (lt_irrefl _ hp)
  let q := abstractStatePosition A (C.index k)
  let v := abstractStateVelocity A (C.index k)
  let c := fun z : U=>max 0 (C.radius k-‖q z-C.center k‖)
  have h : (c z,c z • q z,c z • v z)=(c w,c w • q w,c w • v w) := by
    simpa [abstractActualUnitChartCutoff,hz,hw,c,q,v] using hEq
  have hC : c z=c w := congrArg Prod.fst h
  have hcz : c z≠0 := by
    have hPos : 0<c z := by simpa [abstractActualUnitChartCutoff,hz,c,q] using hp
    exact hPos.ne'
  have hq := congrArg (fun x : K=>x.2.1) h
  have hv := congrArg (fun x : K=>x.2.2) h
  rw [←hC] at hq hv
  exact abstractUnitStateChartCoordinatesUnique A (C.index k) z w hz hw
    (smul_right_injective V hcz hq) (smul_right_injective V hcz hv)

theorem abstractActualCompactUnitBundleSecondCountable [CompactSpace M] (hn : 1≤n) :
    SecondCountableTopology U := by
  letI := abstractActualCompactUnitBundle A hn
  letI := abstractActualUnitBundleHausdorff A
  obtain ⟨C⟩ := abstractContactFiniteChartsExists A
  let f := fun z : U=>fun k : Fin C.count=>abstractActualUnitChartCutoff A C k z
  have hf : Continuous f := continuous_pi (fun k=>abstractActualUnitChartCutoffContinuous A C k)
  have hi := abstractActualUnitFiniteCutoffInjective A C
  letI : SecondCountableTopology V := inferInstanceAs (SecondCountableTopology (Fin n→ℝ))
  letI : SecondCountableTopology K := inferInstanceAs (SecondCountableTopology (ℝ×(V×V)))
  exact ((hf.isClosedEmbedding hi).isEmbedding).secondCountableTopology

theorem abstractActualCompactUnitBundleFirstCountable [CompactSpace M] (hn : 1≤n) :
    FirstCountableTopology U := by
  letI := abstractActualCompactUnitBundleSecondCountable A hn
  infer_instance

end
end HomogeneousRanders
