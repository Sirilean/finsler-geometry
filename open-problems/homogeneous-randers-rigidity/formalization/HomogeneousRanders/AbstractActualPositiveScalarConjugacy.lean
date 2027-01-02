import HomogeneousRanders.AbstractActualBackwardScalarFirstTime
import HomogeneousRanders.ActualPositiveScalarSturm

/-! Positivity of the true scalar curvature on a homogeneous
abstract Finsler manifold gives a uniform positive lower bound
without assuming the manifold compact. A single actual compact
unit fibre suffices, by genuine isometric scalar invariance. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))

include G

theorem abstractActualStateScalarContinuous
    (hn : 2≤n) (hK : AbstractAtlasScalarFlag A) : Continuous (abstractActualStateScalar A) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨i,hi⟩ := A.cover (abstractUnitStateBase A z)
  let F := fun p : AbstractChartPhase n=>abstractAtlasScalarTrace A i p.1 p.2
  have hp := abstractUnitStateSlit A i z hi
  have hF : ContinuousAt F (abstractStatePhaseCoordinates A i z) :=
    (abstractAtlasScalarTraceSmooth A i _ _ hp.1 hp.2).continuousAt
  have hC : ContinuousAt (F ∘ abstractStatePhaseCoordinates A i) z :=
    hF.comp (abstractStatePhaseCoordinatesContinuousAt A i z hi)
  apply hC.congr_of_eventuallyEq
  filter_upwards [(abstractUnitStateBaseContinuous A).continuousAt.eventually ((A.chart i).open_source.mem_nhds hi)] with w hw
  exact abstractActualStateScalarRegistration A G hn hK w i hw

theorem abstractActualHomogeneousPositiveScalarUniform
    (hn : 2≤n) (hK : AbstractAtlasScalarFlag A) (hH : AbstractAtlasHomogeneous A)
    (z₀ : AbstractManifoldUnitState A) (hPos : ∀ z,0<abstractActualStateScalar A z) :
    ∃ c : ℝ,0<c ∧ ∀ z,c^2≤abstractActualStateScalar A z := by
  let x := abstractUnitStateBase A z₀
  let U := {z : AbstractManifoldUnitState A | abstractUnitStateBase A z=x}
  have hU : IsCompact U := abstractUnitStateFibreCompact A (by omega) x
  have hNE : U.Nonempty := ⟨z₀,rfl⟩
  have hCont : ContinuousOn (abstractActualStateScalar A) U :=
    (abstractActualStateScalarContinuous A G hn hK).continuousOn
  obtain ⟨z,hz,hmin⟩ := hU.exists_isMinOn hNE hCont
  let c := Real.sqrt (abstractActualStateScalar A z)
  have hc : 0<c := Real.sqrt_pos.2 (hPos z)
  refine ⟨c,hc,?_⟩
  intro w
  obtain ⟨ψ,hψ⟩ := hH x (abstractUnitStateBase A w)
  let u := abstractAtlasUnitLift A (abstractAtlasIsometryInverse A ψ) w
  have hu : u∈U := by
    change abstractUnitStateBase A u=x
    rw [show u=abstractAtlasUnitLift A (abstractAtlasIsometryInverse A ψ) w from rfl,abstractAtlasUnitLiftBase]
    change ψ.base.symm (abstractUnitStateBase A w)=x
    rw [←hψ,ψ.base.symm_apply_apply]
  have h : abstractActualStateScalar A z ≤ abstractActualStateScalar A u := hmin hu
  have huLift : abstractAtlasUnitLift A ψ u = w :=
    abstractAtlasUnitLiftRightInverse A ψ w
  have he : abstractActualStateScalar A (abstractAtlasUnitLift A ψ u) =
      abstractActualStateScalar A u :=
    abstractActualScalarIsometryInvariant A hn hK ψ u
  rw [huLift] at he
  change c^2≤abstractActualStateScalar A w
  rw [show c^2=abstractActualStateScalar A z from Real.sq_sqrt (hPos z).le,he]
  exact h

theorem abstractActualHomogeneousPositiveScalarConjugacy
    (hn : 2≤n) (hK : AbstractAtlasScalarFlag A) (hH : AbstractAtlasHomogeneous A)
    (z₀ : AbstractManifoldUnitState A) (hPos : ∀ z,0<abstractActualStateScalar A z) :
    ∃ T>0,AbstractAtlasFirstConjugateAt A (fun r=>G.flow r z₀) T := by
  obtain ⟨c,hc,hBound⟩ := abstractActualHomogeneousPositiveScalarUniform A G hn hK hH z₀ hPos
  let κ := fun t=>abstractActualStateScalar A (G.flow t z₀)
  obtain ⟨f,fp,g,gp,hf0,hfp0,hg0,hgp0,hf,hfp,hg,hgp,hW,hIff⟩ :=
    abstractActualScalarConjugateIff A G hn hK z₀
  obtain ⟨t,ht,htB,hzero⟩ := actualScalarSturmPositiveZero κ g gp c hc hg hgp hg0 hgp0
    (fun r hr=>hBound (G.flow r z₀))
  obtain ⟨T,hT,hgT,hNo⟩ := actualFirstPositiveScalarZero g gp hg hg0 hgp0 t ht hzero
  exact ⟨T,hT,hT,(hIff T).mpr hgT,fun r hr hrT hc=>hNo r hr hrT ((hIff r).mp hc)⟩

end
end HomogeneousRanders
