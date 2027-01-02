import HomogeneousRanders.ActualContactExteriorNaturality
import HomogeneousRanders.ActualChartTransition

/-! The literal Finsler Hilbert form and its exterior derivative
agree across the actual chart transition tangent lifts. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped ContDiff BigOperators

abbrev ChartPhase (n : ℕ) := Vec (Fin n)×Vec (Fin n)

def actualChartHilbertCLM {n : ℕ} (L : LocalL n) (z : ChartPhase n) :
    ChartPhase n→L[ℝ]ℝ :=
  (localMomentum L z.1 z.2).comp (ContinuousLinearMap.fst ℝ _ _)

theorem actualChartHilbertCLMSmooth {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) :
    ContDiffAt ℝ ∞ (actualChartHilbertCLM (chartEnergy F C)) (q,v) := by
  let L := chartEnergy F C
  let f := fun (z : ChartPhase n) (w : Vec (Fin n))=>L z.1 w
  let g := fun z : ChartPhase n=>z.2
  have h := actualChartEnergyJointSmooth F C q v hq hv
  have hm : ContDiffAt ℝ ∞ (fun z : ChartPhase n×Vec (Fin n)=>(z.1.1,z.2)) ((q,v),v) := by
    fun_prop
  have hf : ContDiffAt ℝ ∞ (Function.uncurry f) ((q,v),g (q,v)) :=
    ContDiffAt.comp (g:=Function.uncurry L) (f:=fun z : ChartPhase n×Vec (Fin n)=>(z.1.1,z.2)) ((q,v),v) h hm
  have hg : ContDiffAt ℝ ∞ g (q,v) := by fun_prop
  exact (hf.fderiv hg (by simp)).clm_comp contDiffAt_const

def actualPhaseTransition {ι : Type*} [Fintype ι] {n : ℕ}
    (C D : SphereChart ι n) (z : ChartPhase n) : ChartPhase n :=
  (sphereChartTransition C D z.1,fderiv ℝ (sphereChartTransition C D) z.1 z.2)

theorem actualPhaseTransitionSmooth {ι : Type*} [Fintype ι] {n : ℕ}
    (C D : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (ht : C.X q∈D.X '' D.U) :
    ContDiffAt ℝ ∞ (actualPhaseTransition C D) (q,v) := by
  have ha := actualChartTransitionSmooth C D q hq ht
  exact (ha.comp (q,v) contDiffAt_fst).prodMk
    (((ha.fderiv_right (by simp)).comp (q,v) contDiffAt_fst).clm_apply contDiffAt_snd)

theorem actualPhaseTransitionFirstDerivative {ι : Type*} [Fintype ι] {n : ℕ}
    (C D : SphereChart ι n) (q v : Vec (Fin n)) (u : ChartPhase n)
    (hq : q∈C.U) (ht : C.X q∈D.X '' D.U) :
    (fderiv ℝ (actualPhaseTransition C D) (q,v) u).1=
      fderiv ℝ (sphereChartTransition C D) q u.1 := by
  have hψ := (actualPhaseTransitionSmooth C D q v hq ht).differentiableAt (by simp)
  have ha := (actualChartTransitionSmooth C D q hq ht).differentiableAt (by simp)
  have hfst := (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp (q,v) hψ.hasFDerivAt
  have hleft := ha.hasFDerivAt.comp (q,v) (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt
  exact congrArg (fun B : ChartPhase n→L[ℝ]Vec (Fin n)=>B u) (hfst.unique hleft)

theorem actualChartHilbertPullback {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C D : SphereChart ι n) (q v : Vec (Fin n))
    (u : ChartPhase n) (hq : q∈C.U) (ht : C.X q∈D.X '' D.U) (hv : v≠0) :
    actualChartHilbertCLM (chartEnergy F C) (q,v) u=
      actualChartHilbertCLM (chartEnergy F D) (actualPhaseTransition C D (q,v))
        (fderiv ℝ (actualPhaseTransition C D) (q,v) u) := by
  let a := sphereChartTransition C D
  have ha : a q∈D.U := chartInverseInDomain D _ ht
  have hnv : fderiv ℝ a q v≠0 := by
    intro h
    apply hv
    exact actualChartTransitionDerivativeInjective C D q hq ht (by rw [h,map_zero])
  unfold actualChartHilbertCLM
  change localMomentum (chartEnergy F C) q v u.1=
    localMomentum (chartEnergy F D) (a q) (fderiv ℝ a q v)
      (fderiv ℝ (actualPhaseTransition C D) (q,v) u).1
  rw [actualPhaseTransitionFirstDerivative C D q v u hq ht]
  exact crossChartTangentLiftMomentum (chartEnergy F C) (chartEnergy F D) a q v u.1
    ((chartEnergySmoothAtVelocity F C q v hq hv).differentiableAt (by simp))
    ((chartEnergySmoothAtVelocity F D (a q) _ ha hnv).differentiableAt (by simp))
    (Eventually.of_forall fun w=>actualChartTransitionEnergy F C D q w hq ht)

theorem actualChartHilbertExteriorPullback {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C D : SphereChart ι n) (q v : Vec (Fin n))
    (u w : ChartPhase n) (hq : q∈C.U) (ht : C.X q∈D.X '' D.U) (hv : v≠0) :
    actualOneFormExterior (actualChartHilbertCLM (chartEnergy F C)) (q,v) u w=
      actualOneFormExterior (actualChartHilbertCLM (chartEnergy F D))
        (actualPhaseTransition C D (q,v)) (fderiv ℝ (actualPhaseTransition C D) (q,v) u)
          (fderiv ℝ (actualPhaseTransition C D) (q,v) w) := by
  let a := sphereChartTransition C D
  have ha : a q∈D.U := chartInverseInDomain D _ ht
  have hnv : fderiv ℝ a q v≠0 := by
    intro h
    apply hv
    exact actualChartTransitionDerivativeInjective C D q hq ht (by rw [h,map_zero])
  apply actualOneFormExteriorPullback
  · exact (actualChartHilbertCLMSmooth F C q v hq hv).differentiableAt (by simp)
  · exact (actualChartHilbertCLMSmooth F D (a q) _ ha hnv).differentiableAt (by simp)
  · exact actualPhaseTransitionSmooth C D q v hq ht
  · intro a
    filter_upwards [continuous_fst.continuousAt.eventually (chartTransitionNearOverlap C D q hq ht),
      continuous_snd.continuousAt.eventually_ne hv] with z hz hzv
    exact actualChartHilbertPullback F C D z.1 z.2 a hz.1 hz.2 hzv

end
end HomogeneousRanders
