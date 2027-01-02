import HomogeneousRanders.ActualContactRadialFlow
import HomogeneousRanders.ActualSphereActionJointSmoothFlow

/-! The phase-radius extension is genuinely smooth on the slit
and its local chart map preserves the full Hilbert one-form.
No zero-section smoothness or invariant measure is assumed. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped ContDiff

theorem actualContactRadiusSmooth {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (z : Vec ι×Vec ι) (hz : z∈actualContactSlitLocus) :
    ContDiffAt ℝ ∞ (actualContactRadius F) z :=
  F.smoothSlit.contDiffAt (slitAmbientOpen.mem_nhds
    (tangentSlitMember z.1 z.2 hz.1 hz.2.1 hz.2.2))

theorem actualContactUnitNormalizeSmooth {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (z : Vec ι×Vec ι) (hz : z∈actualContactSlitLocus) :
    ContDiffAt ℝ ∞ (actualContactUnitNormalize F) z :=
  contDiffAt_fst.prodMk (((actualContactRadiusSmooth F z hz).inv
    (F.positive _ _ hz.1 hz.2.1 hz.2.2).ne').smul contDiffAt_snd)

theorem actualContactSlitFlowSmooth {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (t : ℝ) (z : Vec ι×Vec ι)
    (hz : z∈actualContactSlitLocus) :
    ContDiffAt ℝ ∞ (actualContactSlitFlow P t) z := by
  have hP := actualSphereActionJointSmoothFlow P.A P.smoothA P.compactA P.flow P.initial P.solution
  have h := hP.contDiffAt.comp z ((contDiffAt_const (c:=t)).prodMk (actualContactUnitNormalizeSmooth F z hz))
  exact h.fst.prodMk ((actualContactRadiusSmooth F z hz).smul h.snd)

theorem actualContactSlitFlowInvariant {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (t : ℝ) (z : Vec ι×Vec ι)
    (hz : z∈actualContactSlitLocus) :
    actualContactSlitFlow P t z∈actualContactSlitLocus := by
  let a := P.flow (actualContactUnitNormalize F z) t
  have ha := P.unitInvariant _ (actualContactNormalizeUnit F z hz) t
  have hr := F.positive _ _ hz.1 hz.2.1 hz.2.2
  have hn : a.2≠0 := by
    intro h
    have hu := ha.2.2
    rw [show (P.flow (actualContactUnitNormalize F z) t).2=0 from h,F.zero _ ha.1] at hu
    norm_num at hu
  exact ⟨ha.1,tangentScaled _ _ _ ha.2.1,smul_ne_zero hr.ne' hn⟩

def actualContactChartWrite {ι : Type*} [Fintype ι] {n : ℕ}
    (C : SphereChart ι n) (z : ChartPhase n) : Vec ι×Vec ι :=
  (C.X z.1,fderiv ℝ C.X z.1 z.2)

theorem actualContactChartWriteSmooth {ι : Type*} [Fintype ι] {n : ℕ}
    (C : SphereChart ι n) (q v : Vec (Fin n)) (hq : q∈C.U) :
    ContDiffAt ℝ ∞ (actualContactChartWrite C) (q,v) := by
  have hC := C.smoothX.contDiffAt (C.openU.mem_nhds hq)
  exact (hC.comp (q,v) contDiffAt_fst).prodMk
    (((hC.fderiv_right (by simp)).comp (q,v) contDiffAt_fst).clm_apply contDiffAt_snd)

theorem actualContactChartWriteSlit {ι : Type*} [Fintype ι] {n : ℕ}
    (C : SphereChart ι n) (q v : Vec (Fin n)) (hq : q∈C.U) (hv : v≠0) :
    actualContactChartWrite C (q,v)∈actualContactSlitLocus :=
  ⟨C.sphereImage q hq,C.tangentImage q hq v,chartTangentNonzero C q v hq hv⟩

theorem actualContactChartWriteDerivativeFirst {ι : Type*} [Fintype ι] {n : ℕ}
    (C : SphereChart ι n) (q v : Vec (Fin n)) (u : ChartPhase n) (hq : q∈C.U) :
    (fderiv ℝ (actualContactChartWrite C) (q,v) u).1=fderiv ℝ C.X q u.1 := by
  have hw := (actualContactChartWriteSmooth C q v hq).differentiableAt (by simp)
  have h1 := (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp (q,v) hw.hasFDerivAt
  have hC := (C.smoothX.contDiffAt (C.openU.mem_nhds hq)).differentiableAt (by simp)
  have h2 := hC.hasFDerivAt.comp (q,v) (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt
  exact congrArg (fun B : ChartPhase n→L[ℝ]Vec ι=>B u) (h1.unique h2)

def actualContactChartSlitFlow {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (C D : SphereChart ι n) (t : ℝ) :
    ChartPhase n→ChartPhase n :=
  actualChartPhaseRead D ∘ actualContactSlitFlow P t ∘ actualContactChartWrite C

theorem actualContactChartSlitFlowSmooth {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (C D : SphereChart ι n) (t : ℝ)
    (q v : Vec (Fin n)) (hq : q∈C.U) (hv : v≠0)
    (hD : (actualContactSlitFlow P t (actualContactChartWrite C (q,v))).1∈D.X '' D.U) :
    ContDiffAt ℝ ∞ (actualContactChartSlitFlow P C D t) (q,v) := by
  exact (actualChartPhaseReadSmooth D _ hD).comp (q,v)
    ((actualContactSlitFlowSmooth P t _ (actualContactChartWriteSlit C q v hq hv)).comp
      (q,v) (actualContactChartWriteSmooth C q v hq))

end
end HomogeneousRanders
