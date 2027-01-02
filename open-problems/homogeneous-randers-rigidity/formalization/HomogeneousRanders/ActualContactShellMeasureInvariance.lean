import HomogeneousRanders.ActualContactShellCharts

/-! Global shell measure invariance by partitioning the actual
source and target stereographic chart pieces, changing variables
on each genuine flow image, and transposing the finite two-chart
sum. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal
open scoped Classical

def contactShellTotalFlow {n : ℕ} {F : SphereMetric (Fin (n+1))}
    {hAtlas : HasAtlas (ι:=Fin (n+1)) n}
    (P : ActualUnitFlowFamily F hAtlas) (t : ℝ) :
    (Vec (Fin (n+1))×Vec (Fin (n+1)))→(Vec (Fin (n+1))×Vec (Fin (n+1))) :=
  (actualContactShellLocus F).piecewise (actualContactSlitFlow P t) id

theorem contactShellTotalFlowMeasurable {n : ℕ} {F : SphereMetric (Fin (n+1))}
    {hAtlas : HasAtlas (ι:=Fin (n+1)) n}
    (P : ActualUnitFlowFamily F hAtlas) (t : ℝ) :
    Measurable (contactShellTotalFlow P t) := by
  apply ContinuousOn.measurable_piecewise _ continuous_id.continuousOn
    (actualContactShellCompact F).isClosed.measurableSet
  intro z hz
  exact (actualContactSlitFlowSmooth P t z hz.1).continuousAt.continuousWithinAt

theorem contactShellTotalFlowOn {n : ℕ} {F : SphereMetric (Fin (n+1))}
    {hAtlas : HasAtlas (ι:=Fin (n+1)) n}
    (P : ActualUnitFlowFamily F hAtlas) (t : ℝ) (z : Vec (Fin (n+1))×Vec (Fin (n+1)))
    (hz : z∈actualContactShellLocus F) :
    contactShellTotalFlow P t z=actualContactSlitFlow P t z :=
  piecewise_eq_of_mem _ _ _ hz

theorem contactShellTotalFlowInvariant {n : ℕ} {F : SphereMetric (Fin (n+1))}
    {hAtlas : HasAtlas (ι:=Fin (n+1)) n}
    (P : ActualUnitFlowFamily F hAtlas) (t : ℝ) (z : Vec (Fin (n+1))×Vec (Fin (n+1)))
    (hz : z∈actualContactShellLocus F) :
    contactShellTotalFlow P t z∈actualContactShellLocus F := by
  rw [contactShellTotalFlowOn P t z hz]
  exact (actualContactShellFlow P t ⟨z,hz⟩).property

theorem contactShellTotalFlowInverse {n : ℕ} {F : SphereMetric (Fin (n+1))}
    {hAtlas : HasAtlas (ι:=Fin (n+1)) n}
    (P : ActualUnitFlowFamily F hAtlas) (t : ℝ) (z : Vec (Fin (n+1))×Vec (Fin (n+1)))
    (hz : z∈actualContactShellLocus F) :
    contactShellTotalFlow P (-t) (contactShellTotalFlow P t z)=z := by
  rw [contactShellTotalFlowOn P (-t) _ (contactShellTotalFlowInvariant P t z hz),
    contactShellTotalFlowOn P t z hz,actualContactSlitFlowGroup P z hz.1,
    add_neg_cancel,actualContactSlitFlowInitial P z hz.1]

def contactFlowSourcePiece {n : ℕ} {F : SphereMetric (Fin (n+1))}
    {hAtlas : HasAtlas (ι:=Fin (n+1)) n}
    (P : ActualUnitFlowFamily F hAtlas) (t : ℝ) (i j : Bool)
    (A : Set (Vec (Fin (n+1))×Vec (Fin (n+1)))) : Set (ChartPhase n) :=
  {z | z∈contactShellChartDomain F i ∧
    contactShellTotalFlow P t (actualContactChartWrite (contactShellChart n i) z)∈A ∧
    contactHemisphereTag (contactShellTotalFlow P t
      (actualContactChartWrite (contactShellChart n i) z)).1=j}

def contactFlowTargetPiece {n : ℕ} {F : SphereMetric (Fin (n+1))}
    {hAtlas : HasAtlas (ι:=Fin (n+1)) n}
    (P : ActualUnitFlowFamily F hAtlas) (t : ℝ) (i j : Bool)
    (A : Set (Vec (Fin (n+1))×Vec (Fin (n+1)))) : Set (ChartPhase n) :=
  {z | z∈contactShellChartDomain F j ∧ actualContactChartWrite (contactShellChart n j) z∈A ∧
    contactHemisphereTag (contactShellTotalFlow P (-t)
      (actualContactChartWrite (contactShellChart n j) z)).1=i}

theorem contactFlowSourcePieceMeasurable {n : ℕ} {F : SphereMetric (Fin (n+1))}
    {hAtlas : HasAtlas (ι:=Fin (n+1)) n}
    (P : ActualUnitFlowFamily F hAtlas) (t : ℝ) (i j : Bool)
    (A : Set (Vec (Fin (n+1))×Vec (Fin (n+1)))) (hA : MeasurableSet A) :
    MeasurableSet (contactFlowSourcePiece P t i j A) := by
  have h := (contactShellTotalFlowMeasurable P t).comp (contactShellChartWriteContinuous i).measurable
  exact (contactShellChartDomainMeasurable F i).inter
    ((hA.preimage h).inter ((measurableSet_singleton j).preimage
      (contactHemisphereTagMeasurable.comp (measurable_fst.comp h))))

theorem contactFlowTargetPieceMeasurable {n : ℕ} {F : SphereMetric (Fin (n+1))}
    {hAtlas : HasAtlas (ι:=Fin (n+1)) n}
    (P : ActualUnitFlowFamily F hAtlas) (t : ℝ) (i j : Bool)
    (A : Set (Vec (Fin (n+1))×Vec (Fin (n+1)))) (hA : MeasurableSet A) :
    MeasurableSet (contactFlowTargetPiece P t i j A) := by
  have hW := (contactShellChartWriteContinuous (n:=n) j).measurable
  have h := (contactShellTotalFlowMeasurable P (-t)).comp hW
  exact (contactShellChartDomainMeasurable F j).inter ((hA.preimage hW).inter
    ((measurableSet_singleton i).preimage
      (contactHemisphereTagMeasurable.comp (measurable_fst.comp h))))

theorem contactFlowChartSourceSafety {n : ℕ} {F : SphereMetric (Fin (n+1))}
    {hAtlas : HasAtlas (ι:=Fin (n+1)) n}
    (P : ActualUnitFlowFamily F hAtlas) (t : ℝ) (i j : Bool)
    (A : Set (Vec (Fin (n+1))×Vec (Fin (n+1)))) (z : ChartPhase n)
    (hz : z∈contactFlowSourcePiece P t i j A) :
    z.1∈(contactShellChart n i).U ∧ z.2≠0 ∧
      (actualContactSlitFlow P t (actualContactChartWrite (contactShellChart n i) z)).1∈
        (contactShellChart n j).X '' (contactShellChart n j).U := by
  let C := contactShellChart n i
  let x := actualContactChartWrite C z
  have hq : z.1∈C.U := by cases i <;> exact mem_univ _
  have hx : x∈actualContactShellLocus F := hz.1.1
  have hv : z.2≠0 := by
    intro h
    exact hx.1.2.2 (by change fderiv ℝ C.X z.1 z.2=0;rw [h,map_zero])
  have hY := contactShellTotalFlowInvariant P t x hx
  have hh := contactHemisphereChartCovers _ hY.1.1
  rw [hz.2.2,contactShellTotalFlowOn P t x hx] at hh
  exact ⟨hq,hv,hh⟩

theorem contactFlowPieceImage {n : ℕ} {F : SphereMetric (Fin (n+1))}
    {hAtlas : HasAtlas (ι:=Fin (n+1)) n}
    (P : ActualUnitFlowFamily F hAtlas) (t : ℝ) (i j : Bool)
    (A : Set (Vec (Fin (n+1))×Vec (Fin (n+1)))) :
    actualContactChartSlitFlow P (contactShellChart n i) (contactShellChart n j) t ''
      contactFlowSourcePiece P t i j A=contactFlowTargetPiece P t i j A := by
  let C := contactShellChart n i
  let D := contactShellChart n j
  let S := contactShellTotalFlow P t
  let T := contactShellTotalFlow P (-t)
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    let x := actualContactChartWrite C z
    let y := S x
    have hx : x∈actualContactShellLocus F := hz.1.1
    have hy := contactShellTotalFlowInvariant P t x hx
    have hi := contactFlowChartSourceSafety P t i j A z hz
    have hyD : y.1∈D.X '' D.U := by
      unfold y
      rw [show S x=actualContactSlitFlow P t x from contactShellTotalFlowOn P t x hx]
      exact hi.2.2
    have he := actualContactChartWriteRead D y hyD hy.1.2.1
    have hW : actualContactChartWrite D (actualContactChartSlitFlow P C D t z)=y := by
      change actualContactChartWrite D (actualChartPhaseRead D (actualContactSlitFlow P t x))=y
      rw [←contactShellTotalFlowOn P t x hx,he]
    change _ ∧ _ ∧ _
    rw [show actualContactChartSlitFlow P (contactShellChart n i) (contactShellChart n j) t z=
      actualContactChartSlitFlow P C D t z from rfl]
    refine ⟨?_,?_,?_⟩
    · exact ⟨by rw [hW];exact hy,by rw [hW];exact hz.2.2⟩
    · rw [hW];exact hz.2.1
    · rw [hW,contactShellTotalFlowInverse P t x hx]
      exact hz.1.2
  · intro hw
    let y := actualContactChartWrite D w
    let x := T y
    have hy : y∈actualContactShellLocus F := hw.1.1
    have hx := contactShellTotalFlowInvariant P (-t) y hy
    have hC := contactHemisphereChartCovers _ hx.1.1
    rw [hw.2.2] at hC
    let z := actualChartPhaseRead C x
    have hW := actualContactChartWriteRead C x hC hx.1.2.1
    have hST : S x=y := by
      have h := contactShellTotalFlowInverse P (-t) y hy
      rwa [neg_neg] at h
    have hz : z∈contactFlowSourcePiece P t i j A := by
      refine ⟨⟨?_,?_⟩,?_,?_⟩
      · rwa [hW]
      · rw [hW];exact hw.2.2
      · rw [hW];exact (show S x ∈ A from hST.symm ▸ hw.2.1)
      · rw [hW];change contactHemisphereTag (S x).1=j;rw [hST]
        exact hw.1.2
    refine ⟨z,hz,?_⟩
    change actualChartPhaseRead D (actualContactSlitFlow P t (actualContactChartWrite C z))=w
    rw [hW,←contactShellTotalFlowOn P t x hx]
    change actualChartPhaseRead D (S x)=w
    rw [hST]
    exact actualContactChartReadWrite D w (by cases j <;> exact mem_univ _)

theorem contactShellMeasurePreserving {n : ℕ} {F : SphereMetric (Fin (n+1))}
    {hAtlas : HasAtlas (ι:=Fin (n+1)) n}
    (P : ActualUnitFlowFamily F hAtlas) (t : ℝ) :
    MeasurePreserving (contactShellTotalFlow P t) (contactShellAmbientMeasure F)
      (contactShellAmbientMeasure F) := by
  classical
  refine ⟨contactShellTotalFlowMeasurable P t,?_⟩
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply (contactShellTotalFlowMeasurable P t) hA,
    contactShellAmbientMeasureApply F _ ((contactShellTotalFlowMeasurable P t) hA),
    contactShellAmbientMeasureApply F A hA]
  let X := fun i j=>contactFlowSourcePiece P t i j A
  let Y := fun i j=>contactFlowTargetPiece P t i j A
  have hX : ∀ i,contactShellChartDomain F i ∩
      (actualContactChartWrite (contactShellChart n i) ⁻¹' (contactShellTotalFlow P t ⁻¹' A))=
        ⋃ j∈(Finset.univ : Finset Bool),X i j := by
    intro i
    ext z
    simp only [mem_iUnion,Finset.mem_univ]
    constructor
    · intro hz
      exact ⟨_,trivial,⟨hz.1,hz.2,rfl⟩⟩
    · rintro ⟨j,_,hj⟩
      exact ⟨hj.1,hj.2.1⟩
  have hY : ∀ j,contactShellChartDomain F j ∩
      (actualContactChartWrite (contactShellChart n j) ⁻¹' A)=
        ⋃ i∈(Finset.univ : Finset Bool),Y i j := by
    intro j
    ext z
    simp only [mem_iUnion,Finset.mem_univ]
    constructor
    · intro hz
      exact ⟨_,trivial,⟨hz.1,hz.2,rfl⟩⟩
    · rintro ⟨i,_,hi⟩
      exact ⟨hi.1,hi.2.1⟩
  have hXd : ∀ i, (↑(Finset.univ : Finset Bool):Set Bool).PairwiseDisjoint (X i) := by
    intro i j hj k hk hjk
    exact Set.disjoint_left.mpr (fun z hz hw=>hjk (hz.2.2.symm.trans hw.2.2))
  have hYd : ∀ j, (↑(Finset.univ : Finset Bool):Set Bool).PairwiseDisjoint (fun i=>Y i j) := by
    intro j i hi k hk hik
    exact Set.disjoint_left.mpr (fun z hz hw=>hik (hz.2.2.symm.trans hw.2.2))
  simp_rw [hX,hY]
  simp_rw [lintegral_biUnion_finset (hXd _) (fun j _=>contactFlowSourcePieceMeasurable P t _ j A hA),
    lintegral_biUnion_finset (hYd _) (fun i _=>contactFlowTargetPieceMeasurable P t i _ A hA)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  have hs := contactFlowChartSourceSafety P t i j A
  have hh := actualContactChartFlowMeasure P (contactShellChart n i) (contactShellChart n j) t
    (X i j) (contactFlowSourcePieceMeasurable P t i j A hA)
    (actualContactChartFlowInjective P _ _ t _ hs) hs
  rw [contactFlowPieceImage P t i j A] at hh
  exact hh.symm

end
end HomogeneousRanders
