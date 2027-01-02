import HomogeneousRanders.ActualContactLocalMeasure

/-! The measurable phase pieces used for change of variables are
injective for the genuine opposite-time inverse, not by assumption
about local flow maps. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set

theorem actualContactNormalizeRadialExpand {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (a : Vec ι×Vec ι) (ha : a∈finslerUnitTangentLocus F)
    (r : ℝ) (hr : 0<r) :
    actualContactUnitNormalize F (actualContactRadialExpand r a)=a := by
  have hR : actualContactRadius F (actualContactRadialExpand r a)=r := by
    change F.F a.1 (r • a.2)=r
    rw [F.posHomogeneous _ _ _ ha.1 ha.2.1 hr,ha.2.2,mul_one]
  unfold actualContactUnitNormalize
  rw [hR]
  change (a.1,r⁻¹ • (r • a.2))=a
  rw [smul_smul,inv_mul_cancel₀ hr.ne',one_smul]

theorem actualContactSlitFlowGroup {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (z : Vec ι×Vec ι) (hz : z∈actualContactSlitLocus)
    (s t : ℝ) :
    actualContactSlitFlow P t (actualContactSlitFlow P s z)=actualContactSlitFlow P (s+t) z := by
  let a := actualContactUnitNormalize F z
  let r := actualContactRadius F z
  let b := P.flow a s
  have hb := P.unitInvariant a (actualContactNormalizeUnit F z hz) s
  have hr : 0<r := F.positive _ _ hz.1 hz.2.1 hz.2.2
  have hR := actualContactSlitFlowRadius P s z hz
  have hN : actualContactUnitNormalize F (actualContactSlitFlow P s z)=b :=
    actualContactNormalizeRadialExpand F b hb r hr
  obtain ⟨L,hL⟩ := P.smoothA.lipschitzWith_of_hasCompactSupport P.compactA (by simp)
  have hG := boundaryActualFlowGroupLaw P.A L hL P.flow P.initial P.solution a s t
  unfold actualContactSlitFlow
  rw [show actualContactRadius F (actualContactRadialExpand r b)=r from hR,
    show actualContactUnitNormalize F (actualContactRadialExpand r b)=b from hN,hG]

theorem actualContactSlitFlowInitial {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (z : Vec ι×Vec ι) (hz : z∈actualContactSlitLocus) :
    actualContactSlitFlow P 0 z=z := by
  unfold actualContactSlitFlow
  rw [P.initial,actualContactNormalizeExpand F z hz]

theorem actualContactSlitFlowInjective {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (t : ℝ) :
    InjOn (actualContactSlitFlow P t) actualContactSlitLocus := by
  intro z hz w hw h
  have h1 := actualContactSlitFlowGroup P z hz t (-t)
  have h2 := actualContactSlitFlowGroup P w hw t (-t)
  rw [add_neg_cancel,actualContactSlitFlowInitial P z hz,h] at h1
  rw [add_neg_cancel,actualContactSlitFlowInitial P w hw] at h2
  exact h1.symm.trans h2

theorem actualContactChartReadWrite {ι : Type*} [Fintype ι] {n : ℕ}
    (C : SphereChart ι n) (z : ChartPhase n) (hz : z.1∈C.U) :
    actualChartPhaseRead C (actualContactChartWrite C z)=z := by
  unfold actualChartPhaseRead actualContactChartWrite
  rw [C.leftInverse z.1 hz,chartDifferentialLeftInverse C z.1 z.2 hz]

theorem actualContactChartWriteRead {ι : Type*} [Fintype ι] {n : ℕ}
    (C : SphereChart ι n) (z : Vec ι×Vec ι)
    (hz : z.1∈C.X '' C.U) (ht : Tangent z.1 z.2) :
    actualContactChartWrite C (actualChartPhaseRead C z)=z := by
  have hq := chartInverseInDomain C _ hz
  have hbase := C.rightInverse _ hz
  have ht' : Tangent (C.X (C.Y z.1)) z.2 := by rw [hbase];exact ht
  unfold actualContactChartWrite actualChartPhaseRead
  have h := chartDifferentialInverseOnTangent C _ _ hq ht'
  rw [hbase] at h
  exact Prod.ext hbase h

theorem actualContactChartFlowInjective {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (C D : SphereChart ι n) (t : ℝ)
    (U : Set (ChartPhase n))
    (hS : ∀ z∈U,z.1∈C.U ∧ z.2≠0 ∧
      (actualContactSlitFlow P t (actualContactChartWrite C z)).1∈D.X '' D.U) :
    InjOn (actualContactChartSlitFlow P C D t) U := by
  intro p hp q hq he
  have hpW := actualContactChartWriteSlit C p.1 p.2 (hS p hp).1 (hS p hp).2.1
  have hqW := actualContactChartWriteSlit C q.1 q.2 (hS q hq).1 (hS q hq).2.1
  have hpf := actualContactSlitFlowInvariant P t _ hpW
  have hqf := actualContactSlitFlowInvariant P t _ hqW
  have h := congrArg (actualContactChartWrite D) he
  change actualContactChartWrite D (actualChartPhaseRead D _) =
    actualContactChartWrite D (actualChartPhaseRead D _) at h
  simp only [Function.comp_apply] at h
  rw [actualContactChartWriteRead D _ (hS p hp).2.2 hpf.2.1,
    actualContactChartWriteRead D _ (hS q hq).2.2 hqf.2.1] at h
  have h' := actualContactSlitFlowInjective P t hpW hqW h
  have hh := congrArg (actualChartPhaseRead C) h'
  rwa [actualContactChartReadWrite C _ (hS p hp).1,actualContactChartReadWrite C _ (hS q hq).1] at hh

end
end HomogeneousRanders
