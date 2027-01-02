import HomogeneousRanders.AbstractActualUnitRicci
import HomogeneousRanders.ActualContactLocalMeasure

/-! Actual local Hilbert one-form and two-form transfer on an arbitrary
smooth strongly convex Finsler atlas, with no sphere identification. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff BigOperators ENNReal
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
set_option linter.unusedSectionVars false in
theorem abstractChartHilbertCLMSmooth (i : I) (q v : Vec (Fin n))
    (hq : q∈(A.chart i).target) (hv : v≠0) :
    ContDiffAt ℝ ∞ (actualChartHilbertCLM (abstractAtlasEnergy A i)) (q,v) := by
  let L := abstractAtlasEnergy A i
  let f := fun (z : ChartPhase n) (w : Vec (Fin n))=>L z.1 w
  let g := fun z : ChartPhase n=>z.2
  have h : ContDiffAt ℝ ∞ (Function.uncurry L) (q,v) :=
    abstractAtlasEnergySmooth A i q v hq hv
  have hm : ContDiffAt ℝ ∞ (fun z : ChartPhase n×Vec (Fin n)=>(z.1.1,z.2)) ((q,v),v) := by
    fun_prop
  have hf : ContDiffAt ℝ ∞ (Function.uncurry f) ((q,v),g (q,v)) := by
    change ContDiffAt ℝ ∞ ((Function.uncurry L) ∘
      (fun z : ChartPhase n × Vec (Fin n)=>(z.1.1,z.2))) ((q,v),v)
    exact h.comp ((q,v),v) hm
  have hg : ContDiffAt ℝ ∞ g (q,v) := by fun_prop
  exact (hf.fderiv hg (by simp)).clm_comp contDiffAt_const

theorem abstractPhaseTransitionFirstDerivative (i j : I) (q v : Vec (Fin n)) (u : ChartPhase n)
    (hq : q∈(A.chart i).target) (ht : (A.chart i).symm q∈(A.chart j).source) :
    (fderiv ℝ (abstractTangentPhaseTransition A i j) (q,v) u).1=
      fderiv ℝ (abstractChartTransition A i j) q u.1 := by
  have hψ := (abstractTangentPhaseTransitionSmooth A i j (q,v) hq ht).differentiableAt (by simp)
  have ha := (A.transitionSmooth i j q hq ht).differentiableAt (by simp)
  have hfst := (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp (q,v) hψ.hasFDerivAt
  have hleft := ha.hasFDerivAt.comp (q,v) (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt
  exact congrArg (fun B : ChartPhase n→L[ℝ]Vec (Fin n)=>B u) (hfst.unique hleft)

theorem abstractChartHilbertPullback (i j : I) (q v : Vec (Fin n))
    (u : ChartPhase n) (hq : q∈(A.chart i).target) (ht : (A.chart i).symm q∈(A.chart j).source) (hv : v≠0) :
    actualChartHilbertCLM (abstractAtlasEnergy A i) (q,v) u=
      actualChartHilbertCLM (abstractAtlasEnergy A j) (abstractTangentPhaseTransition A i j (q,v))
        (fderiv ℝ (abstractTangentPhaseTransition A i j) (q,v) u) := by
  let a := abstractChartTransition A i j
  have ha : a q∈(A.chart j).target := abstractChartTransitionTarget A i j q ht
  have hnv : fderiv ℝ a q v≠0 := by
    intro h
    apply hv
    exact abstractChartTransitionDerivativeInjective A i j q hq ht (by rw [h,map_zero])
  unfold actualChartHilbertCLM
  change localMomentum (abstractAtlasEnergy A i) q v u.1=
    localMomentum (abstractAtlasEnergy A j) (a q) (fderiv ℝ a q v)
      (fderiv ℝ (abstractTangentPhaseTransition A i j) (q,v) u).1
  rw [abstractPhaseTransitionFirstDerivative A i j q v u hq ht]
  have hi : DifferentiableAt ℝ (abstractAtlasEnergy A i q) v :=
    ((abstractAtlasEnergySmooth A i q v hq hv).comp v
      (by fun_prop : ContDiffAt ℝ ∞ (fun y : Vec (Fin n)=>(q,y)) v)).differentiableAt (by simp)
  have hj : DifferentiableAt ℝ (abstractAtlasEnergy A j (a q)) (fderiv ℝ a q v) :=
    ((abstractAtlasEnergySmooth A j (a q) _ ha hnv).comp (fderiv ℝ a q v)
      (by fun_prop : ContDiffAt ℝ ∞ (fun y : Vec (Fin n)=>(a q,y)) (fderiv ℝ a q v))).differentiableAt (by simp)
  exact crossChartTangentLiftMomentum (abstractAtlasEnergy A i) (abstractAtlasEnergy A j) a q v u.1
    hi hj
    (Eventually.of_forall fun w=>abstractChartTransitionEnergy A i j q w hq ht)

set_option linter.unusedSectionVars false in
theorem abstractChartHilbertDerivativeReadout (i : I) (q v a b c d : Vec (Fin n))
    (hq : q∈(A.chart i).target) (hv : v≠0) :
    HasDerivAt (fun t : ℝ=>actualChartHilbert (abstractAtlasEnergy A i) (q+t • a) (v+t • b) c d)
      (actualChartHilbertDerivative (abstractAtlasEnergy A i) q v a b c d) 0 := by
  let L := abstractAtlasEnergy A i
  have hL := abstractAtlasEnergySmooth A i q v hq hv
  have hD : ∀ i,HasDerivAt (fun t : ℝ=>dY L (q+t • a) (v+t • b) i)
      ((matrixAct (mixedXY L q v) a+matrixAct (gMatrix L q v) b) i) 0 := by
    intro i
    let f := fun z : Vec (Fin n)×Vec (Fin n)=>dY L z.1 z.2 i
    have hF : DifferentiableAt ℝ f (q,v) :=
      (localSmoothPartialY L q v hL i).differentiableAt (by simp)
    let line : ℝ → ChartPhase n := fun t => (q+t • a,v+t • b)
    have hline : HasDerivAt line (a,b) 0 :=
      (affineHasDerivAt q a 0).prodMk (affineHasDerivAt v b 0)
    have h0 : line 0 = (q,v) := by simp [line]
    have hD' : HasDerivAt (f ∘ line) (fderiv ℝ f (q,v) (a,b)) 0 :=
      hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline h0.symm
    have hSplit : fderiv ℝ f (q,v) (a,b) =
        (matrixAct (mixedXY L q v) a+matrixAct (gMatrix L q v) b) i := by
      rw [splitProductDerivative f q v a b hF,
        derivativeCoordinateExpansion (fderiv ℝ (fun p=>f (p,v)) q) a,
        derivativeCoordinateExpansion (fderiv ℝ (fun p=>f (q,p)) v) b]
      simp only [f,mixedXY,gMatrix,matrixAct,Pi.add_apply,mul_comm]
    rw [hSplit] at hD'
    exact hD'
  have hh := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>(hD i).mul_const (c i))
  simpa only [actualChartHilbert,actualChartHilbertDerivative,dot,L] using hh

theorem abstractChartHilbertDerivativeCLM (i : I) (q v : Vec (Fin n))
    (u w : ChartPhase n) (hq : q∈(A.chart i).target) (hv : v≠0) :
    (fderiv ℝ (actualChartHilbertCLM (abstractAtlasEnergy A i)) (q,v) u) w=
      actualChartHilbertDerivative (abstractAtlasEnergy A i) q v u.1 u.2 w.1 w.2 := by
  let α : ChartPhase n → (ChartPhase n→L[ℝ]ℝ) :=
    actualChartHilbertCLM (abstractAtlasEnergy A i)
  let line : ℝ → ChartPhase n := fun t => (q+t • u.1,v+t • u.2)
  have hline : HasDerivAt line u 0 := by
    simpa only [line,Prod.eta] using
      (affineHasDerivAt q u.1 0).prodMk (affineHasDerivAt v u.2 0)
  have h0 : line 0 = (q,v) := by simp [line]
  have hα : DifferentiableAt ℝ α (q,v) :=
    (abstractChartHilbertCLMSmooth A i q v hq hv).differentiableAt (by simp)
  have hD : HasDerivAt (α ∘ line) (fderiv ℝ α (q,v) u) 0 :=
    hα.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline h0.symm
  have hConst : HasDerivAt (fun _ : ℝ=>w) 0 0 := hasDerivAt_const 0 w
  have hEval : HasDerivAt (fun t=>α (line t) w) ((fderiv ℝ α (q,v) u) w) 0 := by
    simpa only [Function.comp_apply,map_zero,add_zero] using hD.clm_apply hConst
  have hRead : (fun t=>α (line t) w) =
      (fun t : ℝ=>actualChartHilbert (abstractAtlasEnergy A i)
        (q+t • u.1) (v+t • u.2) w.1 w.2) := by
    funext t
    exact actualChartHilbertCLMRead (abstractAtlasEnergy A i) (line t) w
  rw [hRead] at hEval
  exact hEval.unique (abstractChartHilbertDerivativeReadout A i q v
    u.1 u.2 w.1 w.2 hq hv)


theorem abstractChartExteriorReadout (i : I) (q v : Vec (Fin n))
    (u w : ChartPhase n) (hq : q∈(A.chart i).target) (hv : v≠0) :
    actualOneFormExterior (actualChartHilbertCLM (abstractAtlasEnergy A i)) (q,v) u w=
      actualChartContactTwoForm (abstractAtlasEnergy A i) q v u.1 u.2 w.1 w.2 := by
  rw [actualOneFormExterior,actualChartContactTwoForm,
    abstractChartHilbertDerivativeCLM A i q v u w hq hv,
    abstractChartHilbertDerivativeCLM A i q v w u hq hv]

theorem abstractChartHilbertExteriorPullback (i j : I) (q v : Vec (Fin n))
    (u w : ChartPhase n) (hq : q∈(A.chart i).target)
    (ht : (A.chart i).symm q∈(A.chart j).source) (hv : v≠0) :
    actualOneFormExterior (actualChartHilbertCLM (abstractAtlasEnergy A i)) (q,v) u w=
      actualOneFormExterior (actualChartHilbertCLM (abstractAtlasEnergy A j))
        (abstractTangentPhaseTransition A i j (q,v)) (fderiv ℝ (abstractTangentPhaseTransition A i j) (q,v) u)
          (fderiv ℝ (abstractTangentPhaseTransition A i j) (q,v) w) := by
  let a := abstractChartTransition A i j
  have ha : a q∈(A.chart j).target := abstractChartTransitionTarget A i j q ht
  have hnv : fderiv ℝ a q v≠0 := by
    intro h
    exact hv (abstractChartTransitionDerivativeInjective A i j q hq ht (by rw [h,map_zero]))
  apply actualOneFormExteriorPullback
  · exact (abstractChartHilbertCLMSmooth A i q v hq hv).differentiableAt (by simp)
  · exact (abstractChartHilbertCLMSmooth A j (a q) _ ha hnv).differentiableAt (by simp)
  · exact abstractTangentPhaseTransitionSmooth A i j (q,v) hq ht
  · intro u
    have hNear : ∀ᶠ r in nhds q,r∈(A.chart i).target ∧ (A.chart i).symm r∈(A.chart j).source := by
      filter_upwards [(A.chart i).open_target.mem_nhds hq,
        (((A.chart i).continuousOn_invFun q hq).continuousAt ((A.chart i).open_target.mem_nhds hq)).eventually
          ((A.chart j).open_source.mem_nhds ht)] with r hr hs
      exact ⟨hr,hs⟩
    filter_upwards [continuous_fst.continuousAt.eventually hNear,
      continuous_snd.continuousAt.eventually_ne hv] with z hz hzv
    exact abstractChartHilbertPullback A i j z.1 z.2 u hz.1 hz.2 hzv

theorem abstractChartContactDensityCovariance (i j : I) (q v : Vec (Fin n))
    (hq : q∈(A.chart i).target) (ht : (A.chart i).symm q∈(A.chart j).source) (hv : v≠0) :
    let z := abstractTangentPhaseTransition A i j (q,v)
    let D := phaseLinearMatrix (fderiv ℝ (abstractTangentPhaseTransition A i j) (q,v))
    |D.det| * |(gMatrix (abstractAtlasEnergy A j) z.1 z.2).det|=
      |(gMatrix (abstractAtlasEnergy A i) q v).det| := by
  let z := abstractTangentPhaseTransition A i j (q,v)
  let L := fderiv ℝ (abstractTangentPhaseTransition A i j) (q,v)
  have hzq : z.1∈(A.chart j).target := abstractChartTransitionTarget A i j q ht
  have hzv : z.2≠0 := by
    intro h
    exact hv (abstractChartTransitionDerivativeInjective A i j q hq ht (by change z.2=_;rw [h,map_zero]))
  have hform : ∀ u w,actualChartContactTwoForm (abstractAtlasEnergy A j) z.1 z.2
      (L u).1 (L u).2 (L w).1 (L w).2=
      actualChartContactTwoForm (abstractAtlasEnergy A i) q v u.1 u.2 w.1 w.2 := by
    intro u w
    have h := abstractChartHilbertExteriorPullback A i j q v u w hq ht hv
    rw [abstractChartExteriorReadout A i q v u w hq hv,
      abstractChartExteriorReadout A j z.1 z.2 (L u) (L w) hzq hzv] at h
    exact h.symm
  exact actualSymplecticDensityChange (abstractAtlasEnergy A i) (abstractAtlasEnergy A j)
    q v z.1 z.2 (phaseLinearMatrix L) (actualPhaseJacobianCongruence _ _ _ _ _ _ L hform)

def abstractChartContactDensity (i : I) (z : ChartPhase n) : ℝ≥0∞ :=
  ENNReal.ofReal |(gMatrix (abstractAtlasEnergy A i) z.1 z.2).det|

theorem abstractChartContactMeasureTransfer (i j : I) (U : Set (ChartPhase n))
    (hU : MeasurableSet U) (hB : InjOn (abstractTangentPhaseTransition A i j) U)
    (hS : ∀ z∈U,z.1∈(A.chart i).target ∧
      (A.chart i).symm z.1∈(A.chart j).source ∧ z.2≠0) :
    (∫⁻ z in (abstractTangentPhaseTransition A i j) '' U,abstractChartContactDensity A j z)=
      ∫⁻ z in U,abstractChartContactDensity A i z := by
  letI : Measure.IsAddHaarMeasure (volume : Measure (Vec (Fin n))) :=
    isAddHaarMeasure_volume_pi (Fin n)
  letI : Measure.IsAddHaarMeasure (volume : Measure (ChartPhase n)) := by
    change Measure.IsAddHaarMeasure ((volume : Measure (Vec (Fin n))).prod
      (volume : Measure (Vec (Fin n))))
    infer_instance
  let B := abstractTangentPhaseTransition A i j
  have hS' : ∀ z∈U,DifferentiableAt ℝ B z := fun z hz=>
    (abstractTangentPhaseTransitionSmooth A i j z (hS z hz).1 (hS z hz).2.1).differentiableAt (by simp)
  rw [MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure (ChartPhase n)) hU (fun z hz=>(hS' z hz).hasFDerivAt.hasFDerivWithinAt)
    hB (abstractChartContactDensity A j)]
  apply setLIntegral_congr_fun hU
  intro z hz
  change ENNReal.ofReal |(fderiv ℝ B z).det| *
    ENNReal.ofReal |(gMatrix (abstractAtlasEnergy A j) (B z).1 (B z).2).det| =
    ENNReal.ofReal |(gMatrix (abstractAtlasEnergy A i) z.1 z.2).det|
  have hCov : |(fderiv ℝ B z).det| *
      |(gMatrix (abstractAtlasEnergy A j) (B z).1 (B z).2).det| =
      |(gMatrix (abstractAtlasEnergy A i) z.1 z.2).det| := by
    rw [←actualPhaseLinearMatrixDet (fderiv ℝ B z)]
    exact abstractChartContactDensityCovariance A i j z.1 z.2
      (hS z hz).1 (hS z hz).2.1 (hS z hz).2.2
  calc
    _ = ENNReal.ofReal (|(fderiv ℝ B z).det| *
        |(gMatrix (abstractAtlasEnergy A j) (B z).1 (B z).2).det|) :=
      (ENNReal.ofReal_mul (abs_nonneg _)).symm
    _ = _ := congrArg ENNReal.ofReal hCov

end
end HomogeneousRanders
