import HomogeneousRanders.AbstractActualVariationNormality
import HomogeneousRanders.AbstractNormalJacobiFirstPi

/-! The genuinely differentiated complete flow is a smooth normal
Jacobi field on the abstract manifold for every fixed-base smooth
unit initial family. Smoothness in each chart is bootstrapped
from the actual first-order phase and linear variational ODEs. -/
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

theorem abstractActualInitialVariationSmoothChart
    (hc : AbstractSmoothInitialFamily A c) (i : I) (t : ℝ)
    (hi : abstractUnitStateBase A (G.flow t (c 0))∈(A.chart i).source) :
    ContDiffAt ℝ ∞ (fun r=>abstractTangentCoordinateVelocity A i
      (abstractActualInitialJacobi A G c r)) t := by
  let U : Set ℝ := {r | abstractUnitStateBase A (G.flow r (c 0))∈(A.chart i).source}
  let z := fun r=>abstractStatePhaseCoordinates A i (G.flow r (c 0))
  let a := abstractActualInitialVariationPhase A G c i
  let f := abstractChartPhaseField A i
  let w := fun r=>(z r,a r)
  let H := fun p : AbstractChartPhase n×AbstractChartPhase n=>(f p.1,fderiv ℝ f p.1 p.2)
  have hU : IsOpen U := (A.chart i).open_source.preimage
    ((abstractUnitStateBaseContinuous A).comp (abstractAtlasCompleteFlowContinuous A G (c 0)))
  have hz : ∀ r∈U,HasDerivAt z (f (z r)) r := by
    intro r hr
    obtain ⟨hq,hv⟩ := (abstractAtlasCompleteFlowGlobalGeodesic A G (c 0) r).2 i hr
    exact hq.prodMk hv
  have ha : ∀ r∈U,HasDerivAt a (fderiv ℝ f (z r) (a r)) r :=
    fun r hr=>abstractActualInitialVariationLinearODE A G c hc i r hr
  have hw : ∀ r∈U,HasDerivAt w (H (w r)) r := fun r hr=>(hz r hr).prodMk (ha r hr)
  have hH : ∀ r∈U,ContDiffAt ℝ ∞ H (w r) := by
    intro r hr
    have hf := abstractChartPhaseFieldSmooth A i (z r) (abstractUnitStateSlit A i (G.flow r (c 0)) hr)
    exact (hf.comp (w r) contDiffAt_fst).prodMk
      (((hf.fderiv_right (by simp)).comp (w r) contDiffAt_fst).clm_apply contDiffAt_snd)
  have hfinite : ∀ m : ℕ,ContDiffOn ℝ m w U := by
    intro m
    induction m with
    | zero => exact contDiffOn_zero.mpr (fun r hr=>(hw r hr).continuousAt.continuousWithinAt)
    | succ m ih =>
      have hD : DifferentiableOn ℝ w U := fun r hr=>(hw r hr).differentiableAt.differentiableWithinAt
      have hC : ContDiffOn ℝ m (H∘w) U :=
        fun r hr=>(hH r hr).of_le (show (m:WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top) |>.comp_contDiffWithinAt r (ih r hr)
      have he : ∀ r∈U,fderiv ℝ w r=(1:ℝ→L[ℝ]ℝ).smulRight (H (w r)) := by
        intro r hr
        exact (hw r hr).hasFDerivAt.fderiv
      have hD' : ContDiffOn ℝ m (fderiv ℝ w) U := by
        have hlin : ContDiff ℝ ∞ (fun v : AbstractChartPhase n×AbstractChartPhase n=>
            (1:ℝ→L[ℝ]ℝ).smulRight v) :=
          (ContinuousLinearMap.smulRightL ℝ ℝ (AbstractChartPhase n×AbstractChartPhase n) 1).contDiff
        exact ((hlin.of_le (show (m:WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).comp_contDiffOn hC).congr he
      exact (contDiffOn_succ_iff_fderiv_of_isOpen hU).mpr ⟨hD,by simp,hD'⟩
  have hwt : ContDiffAt ℝ ∞ w t :=
    (contDiffOn_infty.mpr hfinite t hi).contDiffAt (hU.mem_nhds hi)
  have hC := contDiffAt_fst.comp t (contDiffAt_snd.comp t hwt)
  apply hC.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hi] with r hr
  exact abstractActualInitialJacobiCoordinate A G c hc i r hr

theorem abstractActualFixedBaseNormalJacobi
    (hc : AbstractSmoothInitialFamily A c)
    (hbase : ∀ᶠ s in nhds 0,abstractUnitStateBase A (c s)=abstractUnitStateBase A (c 0)) :
    AbstractAtlasNormalJacobi A (fun t=>G.flow t (c 0)) (abstractActualInitialJacobi A G c) ∧
      abstractNormalJacobiZeroAt A (fun t=>G.flow t (c 0)) (abstractActualInitialJacobi A G c) 0 := by
  refine ⟨⟨abstractActualInitialJacobiBase A G c,?_⟩,?_⟩
  · intro i t hi
    exact ⟨abstractActualInitialVariationSmoothChart A G c hc i t hi,
      abstractActualFixedBaseVariationNormal A G c hc hbase i t hi,
      (abstractActualInitialJacobiChartRates A G c hc i t hi).2.deriv⟩
  · intro i hi
    rw [abstractActualInitialJacobiCoordinate A G c hc i 0 hi]
    have he : (fun s=>abstractStatePosition A i (G.flow 0 (c s)))=ᶠ[nhds 0]
        (fun _=>abstractStatePosition A i (c 0)) := by
      filter_upwards [hbase] with s hs
      unfold abstractStatePosition
      rw [G.initial,hs]
    exact HasDerivAt.unique (abstractActualInitialVariationHasDerivAt A G c hc i 0 hi).fst
      ((hasDerivAt_const (0:ℝ) (abstractStatePosition A i (c 0))).congr_of_eventuallyEq he)

theorem abstractActualFixedBaseVariationSinSquare
    (hc : AbstractSmoothInitialFamily A c)
    (hbase : ∀ᶠ s in nhds 0,abstractUnitStateBase A (c s)=abstractUnitStateBase A (c 0))
    (hK : AbstractAtlasConstantFlag A 1)
    (i : I) (hi : abstractUnitStateBase A (G.flow 0 (c 0))∈(A.chart i).source) :
    ∀ t,abstractAtlasGram A (G.flow t (c 0)) (abstractActualInitialJacobi A G c t)
      (abstractActualInitialJacobi A G c t)=(Real.sin t)^2*
        bilinear (gMatrix (abstractAtlasEnergy A i) (abstractStatePosition A i (G.flow 0 (c 0)))
          (abstractStateVelocity A i (G.flow 0 (c 0))))
          (deriv (fun s=>abstractStateVelocity A i (c s)) 0)
          (deriv (fun s=>abstractStateVelocity A i (c s)) 0) := by
  obtain ⟨hJ,h0⟩ := abstractActualFixedBaseNormalJacobi A G c hc hbase
  have h := abstractConstantNormalJacobiSinSquare A (fun t=>G.flow t (c 0))
    (abstractActualInitialJacobi A G c) (abstractAtlasCompleteFlowGlobalGeodesic A G (c 0)) hJ hK h0 i hi
  intro t
  rw [h t]
  unfold abstractNormalJacobiInitialDerivativeGram
  rw [(abstractActualInitialJacobiChartRates A G c hc i 0 hi).1.deriv]
  unfold abstractActualInitialVariationPhase
  have he : (fun s=>abstractStatePhaseCoordinates A i (G.flow 0 (c s)))=
      (fun s=>abstractStatePhaseCoordinates A i (c s)) := funext (fun s=>by rw [G.initial])
  rw [he]
  have hd : HasDerivAt (fun s=>abstractStateVelocity A i (c s)) (deriv (fun s=>abstractStatePhaseCoordinates A i (c s)) 0).2 0 := ((hc.2 i (by rwa [G.initial] at hi)).differentiableAt_one.hasDerivAt).snd
  rw [←hd.deriv]

end
end HomogeneousRanders
