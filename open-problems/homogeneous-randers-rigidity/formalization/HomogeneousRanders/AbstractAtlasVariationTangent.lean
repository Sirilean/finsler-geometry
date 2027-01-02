import HomogeneousRanders.AbstractActualInitialVariation

/-! The initial derivative of the true complete flow is an actual
tangent vector over its current base point. The local variation
equations therefore define a single global Jacobi field, rather
than incompatible chart-dependent vectors. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
  (c : ℝ→AbstractManifoldUnitState A)

theorem abstractActualInitialPositionVariationTransition
    (hc : AbstractSmoothInitialFamily A c) (i j : I) (t : ℝ)
    (hi : abstractUnitStateBase A (G.flow t (c 0))∈(A.chart i).source)
    (hj : abstractUnitStateBase A (G.flow t (c 0))∈(A.chart j).source) :
    (abstractActualInitialVariationPhase A G c j t).1=
      fderiv ℝ (abstractChartTransition A i j)
        (abstractStatePosition A i (G.flow t (c 0))) (abstractActualInitialVariationPhase A G c i t).1 := by
  let d := fun s=>G.flow t (c s)
  let T := abstractChartTransition A i j
  let q := abstractStatePosition A i ∘ d
  have hq := (abstractActualInitialVariationHasDerivAt A G c hc i t hi).fst
  have hjD := (abstractActualInitialVariationHasDerivAt A G c hc j t hj).fst
  have hT := A.transitionSmooth i j (q 0) ((A.chart i).map_source hi)
    (by change (A.chart i).symm (A.chart i (abstractUnitStateBase A (d 0)))∈_;
        rw [(A.chart i).left_inv hi];exact hj)
  have h := (hT.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hq
  have hd := (abstractActualInitialFamilyAtTime A G c hc t).1
  have hnear : (fun s=>abstractStatePosition A j (d s))=ᶠ[nhds 0](fun s=>T (q s)) := by
    filter_upwards [((abstractUnitStateBaseContinuous A).continuousAt.comp hd).eventually
      ((A.chart i).open_source.mem_nhds hi)] with s hs
    change A.chart j (abstractUnitStateBase A (d s))=
      A.chart j ((A.chart i).symm (A.chart i (abstractUnitStateBase A (d s))))
    change abstractUnitStateBase A (d s) ∈ (A.chart i).source at hs
    rw [(A.chart i).left_inv hs]
  exact HasDerivAt.unique hjD (h.congr_of_eventuallyEq hnear)

def abstractActualInitialJacobi (t : ℝ) : AbstractManifoldTangent A :=
  let x := G.flow t (c 0)
  let i := Classical.choose (A.cover (abstractUnitStateBase A x))
  abstractTangentChartMap A i
    (⟨abstractStatePosition A i x,(A.chart i).map_source (Classical.choose_spec (A.cover _))⟩,
      (abstractActualInitialVariationPhase A G c i t).1)

theorem abstractActualInitialJacobiBase (t : ℝ) :
    abstractTangentBase A (abstractActualInitialJacobi A G c t)=abstractUnitStateBase A (G.flow t (c 0)) := by
  have he : abstractTangentBase A (abstractActualInitialJacobi A G c t)=abstractUnitStateBase A (G.flow t (c 0)) := by
    unfold abstractActualInitialJacobi
    exact (A.chart _).left_inv (Classical.choose_spec (A.cover _))
  refine tendsto_nhds_unique (f := fun _ : ℝ => abstractUnitStateBase A (G.flow t (c 0))) (l := 𝓝 (0 : ℝ)) ?_ tendsto_const_nhds
  rw [he]
  exact tendsto_const_nhds

theorem abstractActualInitialJacobiCoordinate (hc : AbstractSmoothInitialFamily A c)
    (i : I) (t : ℝ) (hi : abstractUnitStateBase A (G.flow t (c 0))∈(A.chart i).source) :
    abstractTangentCoordinateVelocity A i (abstractActualInitialJacobi A G c t)=
      (abstractActualInitialVariationPhase A G c i t).1 := by
  let x := G.flow t (c 0)
  let j := Classical.choose (A.cover (abstractUnitStateBase A x))
  have hj : abstractUnitStateBase A x∈(A.chart j).source := Classical.choose_spec (A.cover _)
  unfold abstractActualInitialJacobi
  rw [abstractTangentCoordinateVelocityMk A i j _
    (by change (A.chart j).symm (A.chart j (abstractUnitStateBase A x))∈_;
        rw [(A.chart j).left_inv hj];exact hi)]
  exact (abstractActualInitialPositionVariationTransition A G c hc j i t hj hi).symm

theorem abstractActualInitialJacobiChartRates (hc : AbstractSmoothInitialFamily A c)
    (i : I) (t : ℝ) (hi : abstractUnitStateBase A (G.flow t (c 0))∈(A.chart i).source) :
    let j := fun r=>abstractTangentCoordinateVelocity A i (abstractActualInitialJacobi A G c r)
    let a := abstractActualInitialVariationPhase A G c i
    let z := abstractStatePhaseCoordinates A i ∘ (fun r=>G.flow r (c 0))
    HasDerivAt j (a t).2 t ∧
      HasDerivAt (deriv j) ((-2:ℝ) •
        (matrixAct (sprayBaseMatrix (abstractAtlasEnergy A i) (z t).1 (z t).2) (j t)+
          matrixAct (sprayVerticalMatrix (abstractAtlasEnergy A i) (z t).1 (z t).2) (deriv j t))) t := by
  let j := fun r=>abstractTangentCoordinateVelocity A i (abstractActualInitialJacobi A G c r)
  let a := abstractActualInitialVariationPhase A G c i
  let z := abstractStatePhaseCoordinates A i ∘ (fun r=>G.flow r (c 0))
  have hnear : ∀ᶠ r in nhds t,abstractUnitStateBase A (G.flow r (c 0))∈(A.chart i).source :=
    ((abstractUnitStateBaseContinuous A).continuousAt.comp
      (abstractAtlasCompleteFlowContinuous A G (c 0)).continuousAt).eventually
        ((A.chart i).open_source.mem_nhds hi)
  have he : j=ᶠ[nhds t](fun r=>(a r).1) := hnear.mono
    (fun r hr=>abstractActualInitialJacobiCoordinate A G c hc i r hr)
  have rates : ∀ r,abstractUnitStateBase A (G.flow r (c 0))∈(A.chart i).source →
      HasDerivAt (fun k=>(a k).1) (a r).2 r ∧
      HasDerivAt (fun k=>(a k).2) ((-2:ℝ) •
        (matrixAct (sprayBaseMatrix (abstractAtlasEnergy A i) (z r).1 (z r).2) (a r).1+
          matrixAct (sprayVerticalMatrix (abstractAtlasEnergy A i) (z r).1 (z r).2) (a r).2)) r :=
    fun r hr=>abstractAtlasActualVariationJacobi A i z a r
      (abstractUnitStateSlit A i (G.flow r (c 0)) hr)
      (abstractActualInitialVariationLinearODE A G c hc i r hr)
  have hd := ((rates t hi).1).congr_of_eventuallyEq he
  refine ⟨hd,?_⟩
  have hde : deriv j=ᶠ[nhds t](fun r=>(a r).2) := by
    filter_upwards [hnear,he.eventuallyEq_nhds] with r hr h
    exact h.deriv_eq.trans (rates r hr).1.deriv
  have h := (rates t hi).2.congr_of_eventuallyEq hde
  rwa [←he.eq_of_nhds,←hd.deriv] at h

end
end HomogeneousRanders
