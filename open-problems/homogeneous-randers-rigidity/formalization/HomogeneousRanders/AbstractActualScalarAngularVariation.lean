import HomogeneousRanders.AbstractScalarJacobiZeroIff
import HomogeneousRanders.AbstractActualNormalJacobi

/-! The genuine fixed-base initial variation of the abstract complete
flow has exact variable-scalar angular Gram and terminal derivative
nondegeneracy. This is the actual geometric derivative required by the
common-first-root rank obstruction. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
  (c : ℝ→AbstractManifoldUnitState A)

theorem abstractActualFixedBaseInitialDerivative
    (hc : AbstractSmoothInitialFamily A c)
    (i : I) (hi : abstractUnitStateBase A (G.flow 0 (c 0))∈(A.chart i).source) :
    deriv (fun r=>abstractTangentCoordinateVelocity A i (abstractActualInitialJacobi A G c r)) 0=
      deriv (fun s=>abstractStateVelocity A i (c s)) 0 := by
  rw [(abstractActualInitialJacobiChartRates A G c hc i 0 hi).1.deriv]
  unfold abstractActualInitialVariationPhase
  have he : (fun s=>abstractStatePhaseCoordinates A i (G.flow 0 (c s)))=
      (fun s=>abstractStatePhaseCoordinates A i (c s)) := funext (fun s=>by rw [G.initial])
  rw [he]
  have hd : HasDerivAt (fun s=>abstractStateVelocity A i (c s)) (deriv (fun s=>abstractStatePhaseCoordinates A i (c s)) 0).2 0 := ((hc.2 i (by rwa [G.initial] at hi)).differentiableAt_one.hasDerivAt).snd
  rw [←hd.deriv]

theorem abstractActualScalarFixedBaseVariationZeroIff
    (hc : AbstractSmoothInitialFamily A c)
    (hbase : ∀ᶠ s in nhds 0,abstractUnitStateBase A (c s)=abstractUnitStateBase A (c 0))
    (κ f fp g gp : ℝ→ℝ)
    (hK : AbstractAtlasScalarAlong A (fun t=>G.flow t (c 0)) κ)
    (hf0 : f 0=1) (hfp0 : fp 0=0) (hg0 : g 0=0) (hgp0 : gp 0=1)
    (hf : ∀ t,HasDerivAt f (fp t) t) (hfp : ∀ t,HasDerivAt fp (-κ t*f t) t)
    (hg : ∀ t,HasDerivAt g (gp t) t) (hgp : ∀ t,HasDerivAt gp (-κ t*g t) t)
    (hW : ∀ t,f t*gp t-fp t*g t=1)
    (i : I) (hi : abstractUnitStateBase A (G.flow 0 (c 0))∈(A.chart i).source)
    (hNZ : deriv (fun s=>abstractStateVelocity A i (c s)) 0≠0) :
    (∀ t,abstractNormalJacobiZeroAt A (fun t=>G.flow t (c 0))
      (abstractActualInitialJacobi A G c) t↔g t=0) ∧
    ∀ t,g t=0→∀ j,abstractUnitStateBase A (G.flow t (c 0))∈(A.chart j).source→
      deriv (fun r=>abstractTangentCoordinateVelocity A j (abstractActualInitialJacobi A G c r)) t≠0 := by
  obtain ⟨hJ,h0⟩ := abstractActualFixedBaseNormalJacobi A G c hc hbase
  have hγ := abstractAtlasCompleteFlowGlobalGeodesic A G (c 0)
  have hInit := abstractActualFixedBaseInitialDerivative A G c hc i hi
  exact abstractScalarNormalJacobiZeroAndTerminalDerivative A (fun t=>G.flow t (c 0))
    (abstractActualInitialJacobi A G c) hγ hJ κ f fp g gp hK hf0 hfp0 hg0 hgp0 hf hfp hg hgp hW h0 i hi
    (by rwa [hInit])

end
end HomogeneousRanders
