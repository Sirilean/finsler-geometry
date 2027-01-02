import HomogeneousRanders.ActualContactShellFinite

/-! Any actual slit chart contributes its literal local mass to the
global shell measure. The hemisphere seam causes no omission:
partition by its actual tag, use the proven chart-transition
change of variables, and compare the resulting assigned pieces. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set MeasureTheory
open scoped ENNReal BigOperators

theorem actualContactPhaseTransitionWrite {ι : Type*} [Fintype ι] {n : ℕ}
    (C D : SphereChart ι n) (q v : Vec (Fin n)) (hq : q∈C.U)
    (hD : C.X q∈D.X '' D.U) :
    actualContactChartWrite D (actualPhaseTransition C D (q,v))=actualContactChartWrite C (q,v) := by
  apply Prod.ext
  · exact D.rightInverse _ hD
  · exact actualChartTransitionTangentLift C D q v hq hD

theorem actualContactPhaseTransitionInjective {ι : Type*} [Fintype ι] {n : ℕ}
    (C D : SphereChart ι n) (U : Set (ChartPhase n))
    (hU : ∀ z∈U,z.1∈C.U ∧ C.X z.1∈D.X '' D.U) :
    InjOn (actualPhaseTransition C D) U := by
  intro z hz w hw h
  have hh := congrArg (actualContactChartWrite D) h
  rw [actualContactPhaseTransitionWrite C D z.1 z.2 (hU z hz).1 (hU z hz).2,
    actualContactPhaseTransitionWrite C D w.1 w.2 (hU w hw).1 (hU w hw).2] at hh
  have he := congrArg (actualChartPhaseRead C) hh
  rwa [actualContactChartReadWrite C z (hU z hz).1,actualContactChartReadWrite C w (hU w hw).1] at he

theorem contactShellLocalMassLower {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (C : SphereChart (Fin (n+1)) n)
    (U : Set (ChartPhase n)) (hU : MeasurableSet U)
    (A : Set (Vec (Fin (n+1))×Vec (Fin (n+1)))) (hA : MeasurableSet A)
    (hC : Continuous (actualContactChartWrite C))
    (hS : ∀ z∈U,z.1∈C.U ∧ z.2≠0 ∧ actualContactChartWrite C z∈actualContactShellLocus F ∧
      actualContactChartWrite C z∈A) :
    (∫⁻ z in U,actualChartSymplecticDensity F C z)≤contactShellAmbientMeasure F A := by
  classical
  let X := fun i : Bool=>{z | z∈U ∧ contactHemisphereTag (actualContactChartWrite C z).1=i}
  have hX : ∀ i,MeasurableSet (X i) :=
    fun i=>hU.inter ((measurableSet_singleton i).preimage
      (contactHemisphereTagMeasurable.comp (measurable_fst.comp hC.measurable)))
  have hXdis : (↑(Finset.univ : Finset Bool):Set Bool).PairwiseDisjoint X := by
    intro i hi j hj hij
    exact Set.disjoint_left.mpr (fun z hz hw=>hij (hz.2.symm.trans hw.2))
  have he : U=⋃ i∈(Finset.univ : Finset Bool),X i := by
    ext z
    simp only [mem_iUnion,Finset.mem_univ]
    exact ⟨fun hz=>⟨_,trivial,hz,rfl⟩,fun ⟨i,_,hi⟩=>hi.1⟩
  rw [he,lintegral_biUnion_finset hXdis (fun i _=>hX i),contactShellAmbientMeasureApply F A hA]
  apply Finset.sum_le_sum
  intro i hi
  let D := contactShellChart n i
  have hD : ∀ z∈X i,z.1∈C.U ∧ C.X z.1∈D.X '' D.U ∧ z.2≠0 := by
    intro z hz
    have hs := hS z hz.1
    have hcover := contactHemisphereChartCovers _ hs.2.2.1.1.1
    rw [hz.2] at hcover
    exact ⟨hs.1,hcover,hs.2.1⟩
  have hT := actualContactChartTransitionMeasure F C D (X i) (hX i)
    (actualContactPhaseTransitionInjective C D (X i) (fun z hz=>⟨(hD z hz).1,(hD z hz).2.1⟩)) hD
  rw [←hT]
  apply lintegral_mono_set
  rintro w ⟨z,hz,rfl⟩
  have hW := actualContactPhaseTransitionWrite C D z.1 z.2 (hD z hz).1 (hD z hz).2.1
  have hs := hS z hz.1
  refine ⟨⟨by rw [hW]; exact hs.2.2.1,by rw [hW]; exact hz.2⟩,?_⟩
  change actualContactChartWrite D (actualPhaseTransition C D z) ∈ A
  rw [hW]
  exact hs.2.2.2

end
end HomogeneousRanders
