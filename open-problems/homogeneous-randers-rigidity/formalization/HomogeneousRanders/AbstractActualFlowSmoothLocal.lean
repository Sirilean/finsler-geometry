import HomogeneousRanders.AbstractActualJointTimeFlow
import HomogeneousRanders.ActualSphereActionJointSmoothFlow

/-! All-order local phase flow regularity on the genuine
nonzero tangent manifold. The already established compactly
supported smooth ODE theorem applies to an actual chart ball
inside the slit domain, not to the nonsmooth zero spray.
This supplies genuine joint smooth coordinate germs for
initial data and time. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))

theorem abstractActualFlowLocalSmoothFamily
    (i : I) (p : AbstractChartPhase n) (hp : p∈abstractChartSlit A i) :
    ∃ r>0,∃ ε>0,∃ F : AbstractChartPhase n×ℝ→AbstractChartPhase n,
      ContDiff ℝ ∞ F ∧
      ∀ x : AbstractManifoldUnitState A,∀ _hx : abstractUnitStateBase A x∈(A.chart i).source,
        abstractStatePhaseCoordinates A i x∈Metric.ball p r→
        ∀ t∈Ioo (-ε) ε,
        abstractUnitStateBase A (G.flow t x)∈(A.chart i).source ∧
        abstractStatePhaseCoordinates A i (G.flow t x)=F (abstractStatePhaseCoordinates A i x,t) := by
  obtain ⟨R,hR,hRO⟩ := Metric.mem_nhds_iff.mp ((abstractChartSlitOpen A i).mem_nhds hp)
  let S := Metric.closedBall p (R/2)
  have hSO : S⊆abstractChartSlit A i := fun z hz=>
    hRO (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (by linarith)))
  let f := abstractChartPhaseField A i
  obtain ⟨B,hB,hBK,hEq⟩ := smoothCompactExtensionOfOpenLocal S (isCompact_closedBall _ _) f
    (fun z hz=>⟨f,by
      filter_upwards [(abstractChartSlitOpen A i).mem_nhds (hSO hz)] with w hw
      exact ⟨abstractChartPhaseFieldSmooth A i w hw, fun _=>rfl⟩⟩)
  obtain ⟨Φ,hΦ0,hΦD,hΦC⟩ := smoothCompactActualFlowC1 B hB hBK
  obtain ⟨C,hC⟩ := compactSupportBounded B hB.continuous hBK
  let r := R/4
  let ε := R/(8*((C:ℝ)+1))
  have hr : 0<r := by positivity
  have hε : 0<ε := by positivity
  have hMove : ∀ x t,‖Φ x t-x‖≤(C:ℝ)*|t| := by
    intro x t
    by_cases ht : 0≤t
    · simpa [hΦ0,abs_of_nonneg ht] using radialCurveIncrementBound (Φ x) (fun r=>B (Φ x r)) 0 t C ht
        (fun r _=>hΦD x r) (fun r _=>hC _)
    · have h := radialCurveIncrementBound (Φ x) (fun r=>B (Φ x r)) t 0 C (le_of_not_ge ht)
        (fun r _=>hΦD x r) (fun r _=>hC _)
      simpa [hΦ0,norm_sub_rev,abs_of_nonpos (le_of_not_ge ht)] using h
  have hStay : ∀ x∈Metric.ball p r,∀ t∈Icc (-ε) ε,Φ x t∈S := by
    intro x hx t ht
    have h := hMove x t
    have htime := abs_le.mpr ht
    have hCε : (C:ℝ)*ε≤R/8 := by
      dsimp [ε]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (show 0<8*((C:ℝ)+1) by positivity)).mpr
      nlinarith
    apply Metric.mem_closedBall.mpr
    calc
      dist (Φ x t) p≤dist (Φ x t) x+dist x p:=dist_triangle _ _ _
      _≤(C:ℝ)*ε+r:=add_le_add (by rw [dist_eq_norm];exact h.trans (mul_le_mul_of_nonneg_left htime (by positivity))) (Metric.mem_ball.mp hx).le
      _≤R/2:=by dsimp [r];linarith
  let F := fun z : AbstractChartPhase n×ℝ=>Φ z.1 z.2
  have hF : ContDiff ℝ ∞ F :=
    (actualSphereActionJointSmoothFlow B hB hBK Φ hΦ0 hΦD).comp (contDiff_snd.prodMk contDiff_fst)
  refine ⟨r,hr,ε,hε,F,hF,?_⟩
  intro x hx hball t ht
  let y := abstractStatePhaseCoordinates A i x
  have hD : ∀ t∈Icc (-ε) ε,HasDerivAt (Φ y) (f (Φ y t)) t := by
    intro t ht
    rw [hEq (hStay y hball t ht)]
    exact hΦD y t
  exact abstractActualFlowLocalODEIdentification A G i ε hε (Φ y) hD
    (fun t ht=>hSO (hStay y hball t ht)) x hx (hΦ0 y) t ht

end
end HomogeneousRanders
