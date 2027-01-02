import HomogeneousRanders.AbstractActualGaugeLipschitz
import HomogeneousRanders.ActualSmoothCompactExtension

/-! One actual smooth bounded coordinate phase field agrees with
the canonical spray on a compact annulus around the complete
initial indicatrix. Its global ODE gives uniform short-time
coordinate formulas for the actual geodesic trajectories. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))

theorem abstractActualRadialShortFlow (hn : 1≤n)
    (i : I) (q : (A.chart i).target) :
    ∃ ε>0,∃ F : AbstractChartPhase n→AbstractChartPhase n,∃ L B : NNReal,
      ContDiff ℝ ∞ F ∧ LipschitzWith L F ∧ (∀ z,‖F z‖≤B) ∧
      ∃ Φ : AbstractChartPhase n→ℝ→AbstractChartPhase n,
        (∀ z,Φ z 0=z) ∧ (∀ z t,HasDerivAt (Φ z) (F (Φ z t)) t) ∧
        (∀ u : AbstractGaugeUnit (abstractAtlasGauge A i q),∀ t∈Ioo (-ε) ε,
          abstractUnitStateBase A (G.flow t (abstractChartUnitState A i q u))∈(A.chart i).source ∧
          abstractStatePhaseCoordinates A i (G.flow t (abstractChartUnitState A i q u))=Φ (q.val,u.val) t) := by
  have _haus : T2Space M := inferInstance
  let N := abstractAtlasGauge A i q
  obtain ⟨a,ha,hLo⟩ := abstractGaugeCoercive hn N
  obtain ⟨C,hC,hUp,hLip⟩ := abstractGaugeSmoothLipschitz hn N
    (fun w hw=>(A.normSlitSmooth i q.val w q.property hw).comp w
      (by fun_prop : ContDiffAt ℝ ∞ (fun z : Vec (Fin n)=>(q.val,z)) w))
  obtain ⟨R,hR,hRQ⟩ := Metric.mem_nhds_iff.mp ((A.chart i).open_target.mem_nhds q.property)
  let K : Set (AbstractChartPhase n) := Metric.closedBall q.val (R/2) ×ˢ
    {w : Vec (Fin n) | 1/(2*C)≤‖w‖ ∧ ‖w‖≤2/a}
  have hK : IsCompact K := by
    apply (isCompact_closedBall _ _).prod
    apply (isCompact_closedBall (0:Vec (Fin n)) (2/a)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    intro w hw
    simpa [Metric.mem_closedBall,dist_zero_right] using hw.2
  have hKS : K⊆abstractChartSlit A i := by
    intro z hz
    refine ⟨hRQ (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz.1).trans_lt (by linarith))),?_⟩
    intro h
    have hh := hz.2.1
    rw [h,norm_zero] at hh
    exact (not_le.mpr (by positivity : 0<1/(2*C))) hh
  let f := abstractChartPhaseField A i
  obtain ⟨F,hF,hFc,hEq⟩ := smoothCompactExtensionOfOpenLocal K hK f
    (fun z hz=>⟨f,by
      filter_upwards [(abstractChartSlitOpen A i).mem_nhds (hKS hz)] with w hw
      exact ⟨abstractChartPhaseFieldSmooth A i w hw, fun _=>rfl⟩⟩)
  obtain ⟨L,hL⟩ := hF.lipschitzWith_of_hasCompactSupport hFc (by simp)
  obtain ⟨B,hB⟩ := compactSupportBounded F hF.continuous hFc
  have hSol : ∀ z,∃ Φ : ℝ→AbstractChartPhase n,Φ 0=z ∧
      ∀ t,HasDerivAt Φ (F (Φ t)) t := fun z=>boundedLipschitzGlobalODE F L B hL hB z
  choose Φ h0 hODE using hSol
  let ε := min (R/(4*((B:ℝ)+1))) (min (1/(4*C*((B:ℝ)+1))) (1/(2*a*((B:ℝ)+1))))
  have hε : 0<ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hclose : ∀ z t,‖Φ z t-z‖≤(B:ℝ)*|t| := by
    intro z t
    by_cases h : 0≤t
    · simpa [h0,abs_of_nonneg h] using radialCurveIncrementBound (Φ z) (fun r=>F (Φ z r)) 0 t B h
        (fun r _=>hODE z r) (fun r _=>hB _)
    · have hh := radialCurveIncrementBound (Φ z) (fun r=>F (Φ z r)) t 0 B (le_of_not_ge h)
        (fun r _=>hODE z r) (fun r _=>hB _)
      simpa [h0,norm_sub_rev,abs_of_nonpos (le_of_not_ge h)] using hh
  have hStay : ∀ u : AbstractGaugeUnit N,∀ t∈Icc (-ε) ε,Φ (q.val,u.val) t∈K := by
    intro u t ht
    have h := hclose (q.val,u.val) t
    have ht' : |t|≤ε := abs_le.mpr ht
    have hsmall := h.trans (mul_le_mul_of_nonneg_left ht' (by positivity : 0≤(B:ℝ)))
    have hQ : ‖(Φ (q.val,u.val) t).1-q.val‖≤(B:ℝ)*ε := (norm_fst_le _).trans hsmall
    have hV : ‖(Φ (q.val,u.val) t).2-u.val‖≤(B:ℝ)*ε := (norm_snd_le _).trans hsmall
    have hQε : (B:ℝ)*ε≤R/4 := by
      have hh := (le_div_iff₀ (by positivity : 0<4*((B:ℝ)+1))).mp (min_le_left _ _ : ε≤_)
      nlinarith
    have hVε1 : (B:ℝ)*ε≤1/(4*C) := by
      have hh := (le_div_iff₀ (by positivity : 0<4*C*((B:ℝ)+1))).mp
        ((min_le_right _ _).trans (min_le_left _ _) : ε≤_)
      exact (le_div_iff₀ (by positivity : 0<4*C)).mpr (by nlinarith)
    have hVε2 : (B:ℝ)*ε≤1/(2*a) := by
      have hh := (le_div_iff₀ (by positivity : 0<2*a*((B:ℝ)+1))).mp
        ((min_le_right _ _).trans (min_le_right _ _) : ε≤_)
      exact (le_div_iff₀ (by positivity : 0<2*a)).mpr (by nlinarith)
    have hLow : 1/C≤‖u.val‖ := (div_le_iff₀ hC).mpr (by simpa [u.property,mul_comm] using hUp u.val)
    have hHigh : ‖u.val‖≤1/a := (le_div_iff₀ ha).mpr (by simpa [u.property,mul_comm] using hLo u.val)
    refine ⟨Metric.mem_closedBall.mpr (by rw [dist_eq_norm];linarith),?_⟩
    have hdiff := abs_norm_sub_norm_le ((Φ (q.val,u.val) t).2) u.val
    constructor
    · have hV' := (abs_le.mp (hdiff.trans (hV.trans hVε1))).1
      have haux : 1/(2*C)≤1/C-1/(4*C) := by field_simp;linarith
      linarith
    · have hV' := (abs_le.mp (hdiff.trans (hV.trans hVε2))).2
      have haux : 1/a+1/(2*a)≤2/a := by field_simp;linarith
      linarith
  refine ⟨ε,hε,F,L,B,hF,hL,hB,Φ,h0,hODE,?_⟩
  intro u t ht
  have hS : ∀ t∈Icc (-ε) ε,Φ (q.val,u.val) t∈abstractChartSlit A i :=
    fun r hr=>hKS (hStay u r hr)
  have hODE' : ∀ t∈Icc (-ε) ε,HasDerivAt (Φ (q.val,u.val))
      (abstractChartPhaseField A i (Φ (q.val,u.val) t)) t := by
    intro r hr
    change HasDerivAt (Φ (q.val,u.val)) (f (Φ (q.val,u.val) r)) r
    rw [hEq (hStay u r hr)]
    exact hODE _ _
  have hi : abstractUnitStateBase A (abstractChartUnitState A i q u)∈(A.chart i).source :=
    (A.chart i).map_target q.property
  have hInit : Φ (q.val,u.val) 0=abstractStatePhaseCoordinates A i (abstractChartUnitState A i q u) := by
    rw [h0]
    exact Prod.ext ((A.chart i).right_inv q.property).symm (abstractChartUnitStateVelocity A i q u).symm
  exact abstractActualFlowLocalODEIdentification A G i ε hε (Φ (q.val,u.val)) hODE' hS
    (abstractChartUnitState A i q u) hi hInit t ht

end
end HomogeneousRanders
