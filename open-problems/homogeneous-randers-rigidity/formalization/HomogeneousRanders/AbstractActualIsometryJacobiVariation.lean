import HomogeneousRanders.AbstractActualNormalBaseFamily
import HomogeneousRanders.AbstractScalarIsometryGram
import HomogeneousRanders.AbstractActualExponentialIsometry

/-! Transport genuine initial-family Jacobi fields by actual abstract
Finsler isometries. The true global flow equivariance and actual
chart tangent-map formula identify their derivatives. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
  (ψ : AbstractAtlasIsometry A)

theorem abstractAtlasIsometryPhaseCoordinates (z : AbstractManifoldUnitState A) (i j : I)
    (hi : abstractUnitStateBase A z∈(A.chart i).source)
    (hj : ψ.base (abstractUnitStateBase A z)∈(A.chart j).source) :
    abstractStatePhaseCoordinates A j (abstractAtlasUnitLift A ψ z)=
      (abstractIsometryCoordinateMap A ψ.base i j (abstractStatePosition A i z),
       fderiv ℝ (abstractIsometryCoordinateMap A ψ.base i j) (abstractStatePosition A i z)
        (abstractStateVelocity A i z)) := by
  apply Prod.ext
  · change A.chart j (abstractUnitStateBase A (abstractAtlasUnitLift A ψ z))=
      A.chart j (ψ.base ((A.chart i).symm (A.chart i (abstractUnitStateBase A z))))
    rw [abstractAtlasUnitLiftBase,(A.chart i).left_inv hi]
  · exact abstractAtlasTangentLiftCoordinate A ψ i j z.val hi hj

theorem abstractActualIsometryInitialFamily
    (c : ℝ→AbstractManifoldUnitState A) (hc : AbstractSmoothInitialFamily A c) :
    AbstractSmoothInitialFamily A (abstractAtlasUnitLift A ψ∘c) := by
  let d := abstractAtlasUnitLift A ψ∘c
  refine ⟨(abstractAtlasUnitLiftContinuous A ψ).continuousAt.comp hc.1,?_⟩
  intro j hj
  obtain ⟨i,hi⟩ := A.cover (abstractUnitStateBase A (c 0))
  have hj' : ψ.base (abstractUnitStateBase A (c 0))∈(A.chart j).source := by
    change abstractUnitStateBase A (abstractAtlasUnitLift A ψ (c 0))∈_ at hj
    rwa [abstractAtlasUnitLiftBase] at hj
  let a := abstractIsometryCoordinateMap A ψ.base i j
  let q := abstractStatePosition A i (c 0)
  let v := abstractStateVelocity A i (c 0)
  have hq := (abstractUnitStateSlit A i (c 0) hi).1
  have hqj : ψ.base ((A.chart i).symm q)∈(A.chart j).source := by
    change ψ.base ((A.chart i).symm (A.chart i (abstractUnitStateBase A (c 0))))∈_
    rw [(A.chart i).left_inv hi];exact hj'
  have ha := ψ.smoothF i j q hq hqj
  let H := fun z : AbstractChartPhase n=>(a z.1,fderiv ℝ a z.1 z.2)
  have hfst : ContDiffAt ℝ ∞ (@Prod.fst (Vec (Fin n)) (Vec (Fin n))) (q,v) := contDiffAt_fst
  have hh := ha.comp (q,v) hfst
  have hhD := (ha.fderiv_right (m:=∞) (by simp)).comp (q,v) hfst
  have hH : ContDiffAt ℝ ∞ H (q,v) := hh.prodMk (hhD.clm_apply contDiffAt_snd)
  have hci := hc.2 i hi
  have hbase := (abstractUnitStateBaseContinuous A).continuousAt.comp hc.1
  have hnearI := hbase.eventually ((A.chart i).open_source.mem_nhds hi)
  have hnearJ := (ψ.base.continuous.continuousAt.comp hbase).eventually ((A.chart j).open_source.mem_nhds hj')
  apply ((hH.of_le (by simp)).comp 0 hci).congr_of_eventuallyEq
  filter_upwards [hnearI,hnearJ] with r hrI hrJ
  exact (abstractAtlasIsometryPhaseCoordinates A ψ (c r) i j hrI hrJ)

theorem abstractActualIsometryJacobiVariationCoordinate
    (c : ℝ→AbstractManifoldUnitState A) (hc : AbstractSmoothInitialFamily A c)
    (i j : I) (t : ℝ) (hi : abstractUnitStateBase A (G.flow t (c 0))∈(A.chart i).source)
    (hj : ψ.base (abstractUnitStateBase A (G.flow t (c 0)))∈(A.chart j).source) :
    abstractTangentCoordinateVelocity A j (abstractActualInitialJacobi A G (abstractAtlasUnitLift A ψ∘c) t)=
      fderiv ℝ (abstractIsometryCoordinateMap A ψ.base i j) (abstractStatePosition A i (G.flow t (c 0)))
        (abstractTangentCoordinateVelocity A i (abstractActualInitialJacobi A G c t)) := by
  let d := abstractAtlasUnitLift A ψ∘c
  let a := abstractIsometryCoordinateMap A ψ.base i j
  let z := G.flow t (c 0)
  let q := fun s=>abstractStatePosition A i (G.flow t (c s))
  have hd := abstractActualIsometryInitialFamily A ψ c hc
  have hj' : abstractUnitStateBase A (G.flow t (d 0))∈(A.chart j).source := by
    unfold d; simp only [Function.comp_apply]
    rw [←abstractActualIsometryFlowEquivariant A G ψ (c 0) t,abstractAtlasUnitLiftBase]
    exact hj
  have hqj : ψ.base ((A.chart i).symm (q 0))∈(A.chart j).source := by
    change ψ.base ((A.chart i).symm (A.chart i (abstractUnitStateBase A z)))∈_
    rw [(A.chart i).left_inv hi];exact hj
  have ha := ψ.smoothF i j (q 0) (abstractUnitStateSlit A i z hi).1 hqj
  have hq : HasDerivAt q (abstractActualInitialVariationPhase A G c i t).1 0 := (abstractActualInitialVariationHasDerivAt A G c hc i t hi).fst
  rw [←abstractActualInitialJacobiCoordinate A G c hc i t hi] at hq
  have hD := (ha.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hq
  have hcT := (abstractActualInitialFamilyAtTime A G c hc t).1
  have hbase := (abstractUnitStateBaseContinuous A).continuousAt.comp hcT
  have he : (fun s=>a (q s))=ᶠ[nhds 0](fun s=>abstractStatePosition A j (G.flow t (d s))) := by
    filter_upwards [hbase.eventually ((A.chart i).open_source.mem_nhds hi)] with s hs
    change A.chart j (ψ.base ((A.chart i).symm (A.chart i (abstractUnitStateBase A (G.flow t (c s))))))=_
    change abstractUnitStateBase A (G.flow t (c s)) ∈ (A.chart i).source at hs
    rw [(A.chart i).left_inv hs,show d s=abstractAtlasUnitLift A ψ (c s) from rfl,
      ←abstractActualIsometryFlowEquivariant A G ψ (c s) t,abstractStatePosition,abstractAtlasUnitLiftBase]
  have htarget : HasDerivAt (fun s=>abstractStatePosition A j (G.flow t (d s))) (abstractActualInitialVariationPhase A G d j t).1 0 := (abstractActualInitialVariationHasDerivAt A G d hd j t hj').fst
  rw [←abstractActualInitialJacobiCoordinate A G d hd j t hj'] at htarget
  exact htarget.unique (hD.congr_of_eventuallyEq he.symm)

theorem abstractActualIsometryNormalJacobiVariation
    (c : ℝ→AbstractManifoldUnitState A) (hc : AbstractSmoothInitialFamily A c)
    (hJ : AbstractAtlasNormalJacobi A (fun t=>G.flow t (c 0)) (abstractActualInitialJacobi A G c)) :
    AbstractAtlasNormalJacobi A (fun t=>G.flow t (abstractAtlasUnitLift A ψ (c 0)))
      (abstractActualInitialJacobi A G (abstractAtlasUnitLift A ψ∘c)) := by
  let d := abstractAtlasUnitLift A ψ∘c
  have hd := abstractActualIsometryInitialFamily A ψ c hc
  refine ⟨abstractActualInitialJacobiBase A G d,?_⟩
  intro j t hj
  obtain ⟨i,hi⟩ := A.cover (abstractUnitStateBase A (G.flow t (c 0)))
  let z := G.flow t (c 0)
  let y := G.flow t (d 0)
  have hdy : y=abstractAtlasUnitLift A ψ z := (abstractActualIsometryFlowEquivariant A G ψ (c 0) t).symm
  have hj' : ψ.base (abstractUnitStateBase A z)∈(A.chart j).source := by
    change abstractUnitStateBase A y∈_ at hj
    rwa [hdy,abstractAtlasUnitLiftBase] at hj
  have ha := abstractActualIsometryJacobiVariationCoordinate A G ψ c hc i j t hi hj'
  have hphase := abstractAtlasIsometryPhaseCoordinates A ψ z i j hi hj'
  rw [←hdy] at hphase
  have hpos : abstractStatePosition A j y = abstractIsometryCoordinateMap A ψ.base i j (abstractStatePosition A i z) := congrArg Prod.fst hphase
  have hvel : abstractStateVelocity A j y = fderiv ℝ (abstractIsometryCoordinateMap A ψ.base i j) (abstractStatePosition A i z) (abstractStateVelocity A i z) := congrArg Prod.snd hphase
  have hqj : ψ.base ((A.chart i).symm (abstractStatePosition A i z))∈(A.chart j).source := by
    change ψ.base ((A.chart i).symm (A.chart i (abstractUnitStateBase A z)))∈_
    rw [(A.chart i).left_inv hi];exact hj'
  have hG := abstractIsometryGramTransition A ψ i j (abstractStatePosition A i z)
    (abstractStateVelocity A i z) (abstractStateVelocity A i z)
    (abstractTangentCoordinateVelocity A i (abstractActualInitialJacobi A G c t))
    (abstractUnitStateSlit A i z hi).1 hqj (abstractUnitStateSlit A i z hi).2
  have hN : bilinear (gMatrix (abstractAtlasEnergy A j) (abstractStatePosition A j y)
       (abstractStateVelocity A j y)) (abstractStateVelocity A j y)
       (abstractTangentCoordinateVelocity A j (abstractActualInitialJacobi A G d t))=0 := by
    dsimp only at hG
    change abstractTangentCoordinateVelocity A j (abstractActualInitialJacobi A G d t) = fderiv ℝ (abstractIsometryCoordinateMap A ψ.base i j) (abstractStatePosition A i z) (abstractTangentCoordinateVelocity A i (abstractActualInitialJacobi A G c t)) at ha
    rw [hpos,hvel,ha,hG]
    exact (hJ.2 i t hi).2.1
  exact ⟨abstractActualInitialVariationSmoothChart A G d hd j t hj,hN,
    (abstractActualInitialJacobiChartRates A G d hd j t hj).2.deriv⟩

end
end HomogeneousRanders
