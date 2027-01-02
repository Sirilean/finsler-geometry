import HomogeneousRanders.AbstractActualVariableBaseExponential
import HomogeneousRanders.AbstractScalarCrossChartCurvature
import HomogeneousRanders.LocalScalarCurvatureFunction

/-! A prescribed actual normal base vector at a unit state is
realized by the genuine smooth complete flow of a normalized
varying-base initial family. Its Jacobi field is globally normal
by the actual conserved momentum. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))

theorem abstractActualNormalJacobiInitialMomentum
    (c : ℝ→AbstractManifoldUnitState A) (hc : AbstractSmoothInitialFamily A c)
    (hN : abstractActualVariationMomentum A G c 0=0) :
    AbstractAtlasNormalJacobi A (fun t=>G.flow t (c 0)) (abstractActualInitialJacobi A G c) := by
  refine ⟨abstractActualInitialJacobiBase A G c,?_⟩
  intro i t hi
  have hm := abstractActualVariationMomentumConstant A G c hc t
  rw [hN] at hm
  unfold abstractActualVariationMomentum at hm
  rw [abstractAtlasGramInChart A i _ _ _ rfl (abstractActualInitialJacobiBase A G c t) hi] at hm
  exact ⟨abstractActualInitialVariationSmoothChart A G c hc i t hi,hm,
    (abstractActualInitialJacobiChartRates A G c hc i t hi).2.deriv⟩

theorem abstractActualBaseNormalJacobiExists
    (z : AbstractManifoldUnitState A) (i : I)
    (hi : abstractUnitStateBase A z∈(A.chart i).source) (w : Vec (Fin n))
    (hw : bilinear (gMatrix (abstractAtlasEnergy A i) (abstractStatePosition A i z)
      (abstractStateVelocity A i z)) (abstractStateVelocity A i z) w=0) :
    ∃ J : ℝ→AbstractManifoldTangent A,
      AbstractAtlasNormalJacobi A (fun t=>G.flow t z) J ∧
      abstractTangentCoordinateVelocity A i (J 0)=w := by
  let q := abstractStatePosition A i z
  let v := abstractStateVelocity A i z
  let p := fun s : ℝ=>(q+s • w,v)
  let c := abstractActualVariableNormalizedState A i z ∘ p
  have hp0 : p 0=(q,v) := by simp [p]
  obtain ⟨hqt,hvt⟩ := abstractUnitStateSlit A i z hi
  have hp : ContDiff ℝ ∞ p := by unfold p;fun_prop
  have hpSlit : p 0∈abstractChartSlit A i := by rw [hp0];exact ⟨hqt,hvt⟩
  have hnear : ∀ᶠ s in nhds 0,p s∈abstractChartSlit A i :=
    hp.continuous.continuousAt.eventually ((abstractChartSlitOpen A i).mem_nhds hpSlit)
  have hnorm : A.norm i q v=1 := abstractAtlasUnitCoordinateNorm A i z hi
  have hC0 := abstractActualVariableNormalizedStateCoordinate A i z (p 0) hpSlit
  have hc0 : c 0=z := by
    have hbase : abstractUnitStateBase A (c 0)∈(A.chart i).source := by
      rw [show abstractUnitStateBase A (c 0)=(A.chart i).symm (p 0).1 from hC0.1]
      exact (A.chart i).map_target hpSlit.1
    have hp' := hC0.2
    have hn0 : A.norm i (p 0).1 (p 0).2=1 := by rw [hp0];exact hnorm
    rw [hn0,inv_one,one_smul] at hp'
    change abstractStatePhaseCoordinates A i (c 0) = ((p 0).1, (p 0).2) at hp'
    rw [hp0] at hp'
    exact abstractUnitStateChartCoordinatesUnique A i (c 0) z hbase hi
      (congrArg Prod.fst hp') (congrArg Prod.snd hp')
  obtain ⟨hcC,hcS⟩ := abstractActualVariableNormalizedStateSmooth A i z (p 0) hpSlit
  have hcI : ContDiffAt ℝ 1 (abstractStatePhaseCoordinates A i ∘ c) 0 :=
    (hcS.comp 0 hp.contDiffAt).of_le (by simp)
  have hcCont : ContinuousAt c 0 := hcC.comp hp.continuous.continuousAt
  have hc : AbstractSmoothInitialFamily A c := by
    refine ⟨hcCont,?_⟩
    intro k hk
    have hkz : abstractUnitStateBase A z∈(A.chart k).source := by rwa [hc0] at hk
    have hzTrans : (A.chart i).symm q∈(A.chart k).source := by
      change (A.chart i).symm (A.chart i (abstractUnitStateBase A z))∈_
      rw [(A.chart i).left_inv hi];exact hkz
    have hT := abstractTangentPhaseTransitionSmooth A i k (q,v) hqt hzTrans
    have hbaseI : abstractUnitStateBase A (c 0)∈(A.chart i).source := by rwa [hc0]
    have hbase : ∀ᶠ s in nhds 0,abstractUnitStateBase A (c s)∈(A.chart i).source ∧
        abstractUnitStateBase A (c s)∈(A.chart k).source := by
      have hcc := (abstractUnitStateBaseContinuous A).continuousAt.comp hcCont
      filter_upwards [hcc.eventually ((A.chart i).open_source.mem_nhds hbaseI),
        hcc.eventually ((A.chart k).open_source.mem_nhds hk)] with s hs ht
      exact ⟨hs,ht⟩
    have hs0 : (abstractStatePhaseCoordinates A i ∘ c) 0=(q,v) := by simp [hc0,q,v,abstractStatePhaseCoordinates]
    rw [←hs0] at hT
    apply (hT.of_le (by simp) |>.comp 0 hcI).congr_of_eventuallyEq
    filter_upwards [hbase] with s hs
    exact (abstractStatePhaseTransition A i k (c s) hs.1 hs.2)
  let J := abstractActualInitialJacobi A G c
  have h0i : abstractUnitStateBase A (G.flow 0 (c 0))∈(A.chart i).source := by rwa [G.initial,hc0]
  have hJ0 : abstractTangentCoordinateVelocity A i (J 0)=w := by
    rw [abstractActualInitialJacobiCoordinate A G c hc i 0 h0i]
    have he : (fun s=>abstractStatePosition A i (G.flow 0 (c s)))=ᶠ[nhds 0]
        (fun s=>q+s • w) := by
      filter_upwards [hnear] with s hs
      rw [G.initial]
      exact congrArg Prod.fst (abstractActualVariableNormalizedStateCoordinate A i z (p s) hs).2
    have hd : HasDerivAt (fun s=>abstractStatePosition A i (G.flow 0 (c s))) (abstractActualInitialVariationPhase A G c i 0).1 0 := (abstractActualInitialVariationHasDerivAt A G c hc i 0 h0i).fst
    exact hd.unique ((affineHasDerivAt q w 0).congr_of_eventuallyEq he)
  have hmoment : abstractActualVariationMomentum A G c 0=0 := by
    unfold abstractActualVariationMomentum
    rw [abstractAtlasGramInChart A i _ _ _ rfl (abstractActualInitialJacobiBase A G c 0) h0i]
    unfold abstractAtlasChartGram
    rw [G.initial,hc0,hJ0]
    exact hw
  have hJ := abstractActualNormalJacobiInitialMomentum A G c hc hmoment
  rw [hc0] at hJ
  exact ⟨J,hJ,hJ0⟩

end
end HomogeneousRanders
