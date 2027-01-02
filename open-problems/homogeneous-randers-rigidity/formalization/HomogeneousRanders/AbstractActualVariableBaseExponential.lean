import HomogeneousRanders.AbstractActualFlowGlobalSmooth
import HomogeneousRanders.AbstractActualExponentialGlobalInjective

/-! The actual exponential is jointly smooth at every nonzero
coordinate tangent, with the base point also varying. This is
the genuine moving-base coordinate formula later used to
recover and propagate isometry jets. No assertion of smoothness
of the exponential at zero is needed. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Classical
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
  (i : I) (fallback : AbstractManifoldUnitState A)

def abstractActualVariableNormalizedState (z : AbstractChartPhase n) : AbstractManifoldUnitState A :=
  if hz : z∈abstractChartSlit A i then
    abstractChartUnitState A i ⟨z.1,hz.1⟩
      (abstractGaugeNormalize (abstractAtlasGauge A i ⟨z.1,hz.1⟩) z.2
        (A.normPositive i z.1 z.2 hz.1 hz.2))
  else fallback

theorem abstractActualVariableNormalizedStateCoordinate (z : AbstractChartPhase n)
    (hz : z∈abstractChartSlit A i) :
    abstractUnitStateBase A (abstractActualVariableNormalizedState A i fallback z)=(A.chart i).symm z.1 ∧
      abstractStatePhaseCoordinates A i (abstractActualVariableNormalizedState A i fallback z)=
        (z.1,(A.norm i z.1 z.2)⁻¹ • z.2) := by
  unfold abstractActualVariableNormalizedState
  rw [dif_pos hz]
  exact ⟨rfl,Prod.ext ((A.chart i).right_inv hz.1)
    (abstractChartUnitStateVelocity A i _ _)⟩

theorem abstractActualVariableNormalizedStateSmooth (z : AbstractChartPhase n)
    (hz : z∈abstractChartSlit A i) :
    ContinuousAt (abstractActualVariableNormalizedState A i fallback) z ∧
      ContDiffAt ℝ ∞ (abstractStatePhaseCoordinates A i ∘ abstractActualVariableNormalizedState A i fallback) z := by
  let U := abstractChartSlit A i
  let F := abstractActualVariableNormalizedState A i fallback
  let H := fun z : AbstractChartPhase n=>(z.1,(A.norm i z.1 z.2)⁻¹ • z.2)
  have hH : ContDiffAt ℝ ∞ H z := contDiffAt_fst.prodMk
    (((A.normSlitSmooth i z.1 z.2 hz.1 hz.2).inv
      (A.normPositive i z.1 z.2 hz.1 hz.2).ne').smul contDiffAt_snd)
  have hnear : (abstractStatePhaseCoordinates A i ∘ F)=ᶠ[nhds z] H := by
    filter_upwards [(abstractChartSlitOpen A i).mem_nhds hz] with r hr
    exact (abstractActualVariableNormalizedStateCoordinate A i fallback r hr).2
  have hphase := hH.congr_of_eventuallyEq hnear
  let B : U→AbstractTangentChartDomain A i := fun w=>⟨⟨w.val.1,w.property.1⟩,
    (A.norm i w.val.1 w.val.2)⁻¹ • w.val.2⟩
  have hB : ContinuousAt B ⟨z,hz⟩ := by
    have h := hH.continuousAt.comp (show ContinuousAt (Subtype.val : U → AbstractChartPhase n) ⟨z,hz⟩ from continuous_subtype_val.continuousAt)
    unfold B
    apply ContinuousAt.prodMk
    · apply tendsto_subtype_rng.mpr
      exact continuous_fst.continuousAt.comp continuous_subtype_val.continuousAt
    · exact continuous_snd.continuousAt.comp h
  have hEq : U.restrict F=(fun w : U=>⟨abstractTangentChartMap A i (B w),by
    have hh : abstractTangentChartMap A i (B w)=(F w.val).val := by
      unfold F abstractActualVariableNormalizedState
      rw [dif_pos w.property]
      rfl
    rw [hh];exact (F w.val).property⟩) := by
    funext w
    apply Subtype.ext
    change (F w.val).val = abstractTangentChartMap A i (B w)
    unfold F abstractActualVariableNormalizedState
    rw [dif_pos w.property]
    rfl
  have hc : ContinuousWithinAt F U z := by
    rw [continuousWithinAt_iff_continuousAt_restrict _ (show z∈U from hz),hEq]
    apply tendsto_subtype_rng.mpr
    exact (abstractTangentChartMapContinuous A i).continuousAt.comp hB
  exact ⟨hc.continuousAt ((abstractChartSlitOpen A i).mem_nhds hz),hphase⟩

def abstractActualVariableExponential (σ : ℝ) (z : AbstractChartPhase n) : M :=
  if z.1∈(A.chart i).target then
    if z.2=0 then (A.chart i).symm z.1
    else abstractUnitStateBase A (G.flow (σ*A.norm i z.1 z.2)
      (abstractActualVariableNormalizedState A i fallback z))
  else abstractUnitStateBase A fallback

theorem abstractActualVariableExponentialAgree (q : (A.chart i).target)
    (u₀ : AbstractGaugeUnit (abstractAtlasGauge A i q)) (σ : ℝ) (w : Vec (Fin n)) :
    abstractActualVariableExponential A G i fallback σ (q.val,w)=
      abstractActualSignedExp A G i q u₀ σ w := by
  by_cases h : w=0
  · subst w
    unfold abstractActualVariableExponential
    rw [if_pos q.property,if_pos rfl,abstractActualSignedExpZero]
  · unfold abstractActualVariableExponential abstractActualSignedExp abstractActualVariableNormalizedState
    rw [if_pos q.property,if_neg h,dif_pos (show (q.val,w)∈abstractChartSlit A i from ⟨q.property,h⟩)]
    unfold abstractActualRadialInitial
    rw [dif_neg h]
    rfl

theorem abstractActualVariableExponentialSmooth
    (σ : ℝ) (z : AbstractChartPhase n) (hz : z∈abstractChartSlit A i) (j : I)
    (hj : abstractActualVariableExponential A G i fallback σ z∈(A.chart j).source) :
    ContinuousAt (abstractActualVariableExponential A G i fallback σ) z ∧
      ContDiffAt ℝ ∞ ((A.chart j)∘abstractActualVariableExponential A G i fallback σ) z := by
  let c := abstractActualVariableNormalizedState A i fallback
  let E := abstractActualVariableExponential A G i fallback σ
  let t := σ*A.norm i z.1 z.2
  have hBase := (abstractActualVariableNormalizedStateCoordinate A i fallback z hz).1
  have hi : abstractUnitStateBase A (c z)∈(A.chart i).source := by
    rw [hBase];exact (A.chart i).map_target hz.1
  have hE : E z=abstractUnitStateBase A (G.flow t (c z)) := by
    unfold E abstractActualVariableExponential
    rw [if_pos hz.1,if_neg hz.2]
  change E z ∈ (A.chart j).source at hj
  rw [hE] at hj
  obtain ⟨H,hH,hEq⟩ := abstractActualJointTimeChartSmooth A G t (c z) i j hi hj
  obtain ⟨hc,hcS⟩ := abstractActualVariableNormalizedStateSmooth A i fallback z hz
  have hN := A.normSlitSmooth i z.1 z.2 hz.1 hz.2
  have hT : ContDiffAt ℝ ∞ (fun w : AbstractChartPhase n=>σ*A.norm i w.1 w.2) z :=
    contDiffAt_const.mul hN
  have hmap : ContinuousAt (fun w : AbstractChartPhase n=>(c w,σ*A.norm i w.1 w.2)) z :=
    hc.prodMk hT.continuousAt
  have hnear := hmap.eventually hEq
  have hnearslit := (abstractChartSlitOpen A i).mem_nhds hz
  have hc' : ContDiffAt ℝ ∞ ((A.chart j)∘E) z := by
    have h := contDiffAt_fst.comp z (hH.comp z (hcS.prodMk hT))
    apply h.congr_of_eventuallyEq
    filter_upwards [hnear,hnearslit] with w hw hws
    change A.chart j (E w)=(H (abstractStatePhaseCoordinates A i (c w),σ*A.norm i w.1 w.2)).1
    unfold E abstractActualVariableExponential
    rw [if_pos hws.1,if_neg hws.2]
    exact congrArg Prod.fst hw.2
  have hsource : ∀ᶠ w in nhds z,E w∈(A.chart j).source := by
    filter_upwards [hnear,hnearslit] with w hw hs
    unfold E abstractActualVariableExponential
    rw [if_pos hs.1,if_neg hs.2]
    exact hw.1
  have he : E=ᶠ[nhds z] ((A.chart j).symm∘((A.chart j)∘E)) := hsource.mono
    (fun w hw=>((A.chart j).left_inv hw).symm)
  have hCont := ((A.chart j).continuousOn_invFun _ ((A.chart j).map_source hj)).continuousAt
    ((A.chart j).open_target.mem_nhds ((A.chart j).map_source hj))
  rw [←hE] at hCont
  have hcomp : ContinuousAt ((A.chart j).symm ∘ ((A.chart j) ∘ E)) z := by
    apply ContinuousAt.comp
    · exact hCont
    · exact hc'.continuousAt
  exact ⟨hcomp.congr he.symm,hc'⟩

end
end HomogeneousRanders
