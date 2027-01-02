import HomogeneousRanders.AbstractScalarCurvatureRegistration
import HomogeneousRanders.ActualLinearVariationalUniqueness

/-! Uniqueness for the original all-chart abstract normal Jacobi
field at zero phase. A nontrivial normal field initially zero cannot
have zero initial derivative. The compact local coefficient bound and
connected overlap propagation are actual, not a scalar ansatz. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (γ : ℝ→AbstractManifoldUnitState A) (J : ℝ→AbstractManifoldTangent A)

def abstractJacobiChartPhase (i : I) (t : ℝ) : AbstractChartPhase n :=
  (abstractTangentCoordinateVelocity A i (J t),deriv (fun r=>abstractTangentCoordinateVelocity A i (J r)) t)

-- The base curve must occur explicitly in the phase-zero transition.
theorem abstractJacobiChartPhaseZeroTransition
    (hγ : AbstractAtlasGlobalUnitGeodesic A γ) (hJ : AbstractAtlasNormalJacobi A γ J)
    (i k : I) (t : ℝ) (hi : abstractUnitStateBase A (γ t)∈(A.chart i).source)
    (hk : abstractUnitStateBase A (γ t)∈(A.chart k).source)
    (hz : abstractJacobiChartPhase A J i t=0) : abstractJacobiChartPhase A J k t=0 := by
  let q := fun r=>abstractStatePosition A i (γ r)
  let v := fun r=>abstractStateVelocity A i (γ r)
  let j := fun r=>abstractTangentCoordinateVelocity A i (J r)
  let l := fun r=>abstractTangentCoordinateVelocity A k (J r)
  let a := abstractChartTransition A i k
  have hj0 : j t=0 := congrArg Prod.fst hz
  have hjd0 : deriv j t=0 := congrArg Prod.snd hz
  have hqk : (A.chart i).symm (q t)∈(A.chart k).source := by
    change (A.chart i).symm (A.chart i (abstractUnitStateBase A (γ t)))∈_
    rw [(A.chart i).left_inv hi];exact hk
  have hqt := (abstractUnitStateSlit A i (γ t) hi).1
  have hq := ((hγ t).2 i hi).1
  have hjs := (hJ.2 i t hi).1
  have hnear : ∀ᶠ r in nhds t,abstractUnitStateBase A (γ r)∈(A.chart i).source ∧
      abstractUnitStateBase A (γ r)∈(A.chart k).source := by
    have hc := (abstractUnitStateBaseContinuous A).continuousAt.comp (hγ t).1
    filter_upwards [hc.eventually ((A.chart i).open_source.mem_nhds hi),hc.eventually ((A.chart k).open_source.mem_nhds hk)] with r hr hs
    exact ⟨hr,hs⟩
  have he : (fun r=>fderiv ℝ a (q r) (j r))=ᶠ[nhds t] l := by
    filter_upwards [hnear] with r hr
    have hh := abstractTangentCoordinateTransition A (J r) i k (by rw [hJ.1 r];exact hr.1) (by rw [hJ.1 r];exact hr.2)
    rw [hJ.1 r] at hh
    exact hh.symm
  have hA := ((A.transitionSmooth i k (q t) hqt hqk).fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hq
  have hd := (hA.clm_apply (hjs.differentiableAt (by simp)).hasDerivAt).congr_of_eventuallyEq he.symm
  apply Prod.ext
  · change l t=0
    rw [←he.eq_of_nhds,hj0,map_zero]
  · change deriv l t=0
    rw [hd.deriv];simp [j,hj0,hjd0]

theorem abstractJacobiChartPhaseODE
    (hγ : AbstractAtlasGlobalUnitGeodesic A γ) (hJ : AbstractAtlasNormalJacobi A γ J)
    (i : I) (t : ℝ) (hi : abstractUnitStateBase A (γ t)∈(A.chart i).source) :
    HasDerivAt (abstractJacobiChartPhase A J i)
      (fderiv ℝ (abstractChartPhaseField A i) (abstractStatePhaseCoordinates A i (γ t))
        (abstractJacobiChartPhase A J i t)) t := by
  have _baseContinuity := (hγ t).1
  obtain ⟨hjs,hjn,hjlin⟩ := hJ.2 i t hi
  let j := fun r=>abstractTangentCoordinateVelocity A i (J r)
  have hj : HasDerivAt j (deriv j t) t := (hjs.differentiableAt (by simp)).hasDerivAt
  have hjd : HasDerivAt (deriv j) (deriv (deriv j) t) t :=
    ((hjs.fderiv_right (m := ∞) (by simp) |>.clm_apply (contDiffAt_const (c := (1:ℝ)))).differentiableAt (by simp)).hasDerivAt
  rw [abstractAtlasPhaseLinearization A i (abstractStatePhaseCoordinates A i (γ t)) _ (abstractUnitStateSlit A i (γ t) hi)]
  change HasDerivAt _ (deriv j t, (-2:ℝ) • (matrixAct (sprayBaseMatrix (abstractAtlasEnergy A i) _ _) (j t) + matrixAct (sprayVerticalMatrix (abstractAtlasEnergy A i) _ _) (deriv j t))) t
  have hd : HasDerivAt (abstractJacobiChartPhase A J i) (deriv j t,deriv (deriv j) t) t := hj.prodMk hjd
  change deriv (deriv j) t = _ at hjlin
  rw [hjlin] at hd
  exact hd

theorem abstractJacobiChartIntervalZero
    (hγ : AbstractAtlasGlobalUnitGeodesic A γ) (hJ : AbstractAtlasNormalJacobi A γ J)
    (i : I) (a b r : ℝ) (hr : r∈Icc a b)
    (hi : ∀ t∈Icc a b,abstractUnitStateBase A (γ t)∈(A.chart i).source)
    (h0 : abstractJacobiChartPhase A J i r=0) :
    ∀ t∈Icc a b,abstractJacobiChartPhase A J i t=0 := by
  let D := fun t=>fderiv ℝ (abstractChartPhaseField A i) (abstractStatePhaseCoordinates A i (γ t))
  have hD : ContinuousOn D (Icc a b) := by
    intro t ht
    obtain ⟨hq,hv⟩ := (hγ t).2 i (hi t ht)
    have hP := hq.continuousAt.prodMk hv.continuousAt
    have hF := abstractChartPhaseFieldSmooth A i (abstractStatePhaseCoordinates A i (γ t))
      (abstractUnitStateSlit A i (γ t) (hi t ht))
    exact ((hF.fderiv_right (m := ∞) (by simp)).continuousAt.comp (f:=fun t=>abstractStatePhaseCoordinates A i (γ t)) hP).continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hD.norm
  let C := max B 0
  have hC : ∀ t∈Icc a b,‖D t‖≤C := fun t ht=>(hB ⟨t,ht,rfl⟩).trans (le_max_left _ _)
  exact actualLinearVariationUniqueOnInterval D (abstractJacobiChartPhase A J i) (fun _=>0)
    a b r C hr (le_max_right _ _) hC
    (fun t ht=>abstractJacobiChartPhaseODE A γ J hγ hJ i t (hi t ht))
    (fun t ht=>by simpa using hasDerivAt_const t (0:AbstractChartPhase n)) h0

theorem abstractNormalJacobiZeroPhaseUnique
    (hγ : AbstractAtlasGlobalUnitGeodesic A γ) (hJ : AbstractAtlasNormalJacobi A γ J)
    (i : I) (r : ℝ) (hi : abstractUnitStateBase A (γ r)∈(A.chart i).source)
    (h0 : abstractJacobiChartPhase A J i r=0) :
    ∀ t,abstractNormalJacobiZeroAt A γ J t := by
  let S := {t : ℝ | ∀ i,abstractUnitStateBase A (γ t)∈(A.chart i).source→abstractJacobiChartPhase A J i t=0}
  have hComp : IsOpen Sᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨k,hk⟩ := A.cover (abstractUnitStateBase A (γ t))
    have hNZ : abstractJacobiChartPhase A J k t≠0 := by
      intro h
      apply ht
      intro l hl
      exact abstractJacobiChartPhaseZeroTransition A γ J hγ hJ k l t hk hl h
    have hnear : ∀ᶠ s in nhds t,abstractUnitStateBase A (γ s)∈(A.chart k).source :=
      ((abstractUnitStateBaseContinuous A).continuousAt.comp (hγ t).1).eventually
        ((A.chart k).open_source.mem_nhds hk)
    have hJc := (hJ.2 k t hk).1
    have hphase : ContinuousAt (abstractJacobiChartPhase A J k) t :=
      hJc.continuousAt.prodMk ((hJc.fderiv_right (m := ∞) (by simp) |>.clm_apply (contDiffAt_const (c := (1:ℝ)))).continuousAt)
    filter_upwards [hnear,hphase.eventually_ne hNZ] with t' ht' hNZ'
    exact fun hs=>hNZ' (hs k ht')
  have hSc : IsClosed S := by simpa using hComp.isClosed_compl
  have hSo : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨k,hk⟩ := A.cover (abstractUnitStateBase A (γ t))
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp
      (((abstractUnitStateBaseContinuous A).continuousAt.comp (hγ t).1).eventually
        ((A.chart k).open_source.mem_nhds hk))
    let a := t-ε/2
    let b := t+ε/2
    have htI : t∈Ioo a b := ⟨by dsimp [a];linarith,by dsimp [b];linarith⟩
    have hchart : ∀ s∈Icc a b,abstractUnitStateBase A (γ s)∈(A.chart k).source := by
      intro s hs
      apply hball
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      dsimp [a,b] at hs
      exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have he := abstractJacobiChartIntervalZero A γ J hγ hJ k a b t
      ⟨htI.1.le,htI.2.le⟩ hchart (ht k hk)
    filter_upwards [Ioo_mem_nhds htI.1 htI.2] with s hs
    intro l hl
    have hs' : s∈Icc a b := ⟨hs.1.le,hs.2.le⟩
    exact abstractJacobiChartPhaseZeroTransition A γ J hγ hJ k l s (hchart s hs') hl (he s hs')
  have hr : r∈S := fun k hk=>abstractJacobiChartPhaseZeroTransition A γ J hγ hJ i k r hi hk h0
  have hall := IsClopen.eq_univ ⟨hSc,hSo⟩ ⟨r,hr⟩
  intro t k hk
  have ht : t∈S := by rw [hall];exact mem_univ _
  exact congrArg Prod.fst (ht k hk)

end
end HomogeneousRanders
