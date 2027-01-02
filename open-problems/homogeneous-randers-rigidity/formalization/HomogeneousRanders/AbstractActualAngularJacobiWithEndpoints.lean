import HomogeneousRanders.AbstractActualUnitCurveNormal
import HomogeneousRanders.AbstractScalarConjugateIff
import HomogeneousRanders.AbstractActualScalarCurvatureSmooth

/-! At each actual unit state in dimension at least two, the
true fixed-base angular variation contains a nonzero Jacobi
field initially zero. The derivative of radial normalization
cannot annihilate a nonzero normal direction. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))

theorem abstractActualAngularJacobiWithInitialAndEndpoint
    (z : AbstractManifoldUnitState A) (i : I)
    (hi : abstractUnitStateBase A z∈(A.chart i).source) (w : Vec (Fin n))
    (hw : bilinear (gMatrix (abstractAtlasEnergy A i) (abstractStatePosition A i z)
      (abstractStateVelocity A i z)) (abstractStateVelocity A i z) w=0)
    (T : ℝ) (hEnd : ∀ y : AbstractManifoldUnitState A,
      abstractUnitStateBase A y=abstractUnitStateBase A z→
      abstractUnitStateBase A (G.flow T y)=abstractUnitStateBase A (G.flow T z)) :
    ∃ J : ℝ→AbstractManifoldTangent A,
      AbstractAtlasNormalJacobi A (fun t=>G.flow t z) J ∧
      abstractNormalJacobiZeroAt A (fun t=>G.flow t z) J 0 ∧
      deriv (fun r=>abstractTangentCoordinateVelocity A i (J r)) 0=w ∧
      abstractNormalJacobiZeroAt A (fun t=>G.flow t z) J T := by
  let q := abstractStatePosition A i z
  let v := abstractStateVelocity A i z
  let p := fun s : ℝ=>(q,v+s • w)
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
    rw [hp0,hnorm,inv_one,one_smul] at hp'
    have hpc : abstractStatePhaseCoordinates A i (c 0)=(q,v) := by
      change abstractStatePhaseCoordinates A i
        (abstractActualVariableNormalizedState A i z (p 0))=(q,v)
      rw [hp0]
      exact hp'
    exact abstractUnitStateChartCoordinatesUnique A i (c 0) z hbase hi
      (congrArg Prod.fst hpc) (congrArg Prod.snd hpc)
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
    exact abstractStatePhaseTransition A i k (c s) hs.1 hs.2
  let J := abstractActualInitialJacobi A G c
  have hbase : ∀ᶠ s in nhds 0,abstractUnitStateBase A (c s)=abstractUnitStateBase A (c 0) := by
    filter_upwards [hnear] with s hs
    exact (abstractActualVariableNormalizedStateCoordinate A i z (p s) hs).1.trans hC0.1.symm
  obtain ⟨hJ,hzero⟩ := abstractActualFixedBaseNormalJacobi A G c hc hbase
  have h0i : abstractUnitStateBase A (G.flow 0 (c 0))∈(A.chart i).source := by rwa [G.initial,hc0]
  have hJd := abstractActualFixedBaseInitialDerivative A G c hc i h0i
  let ν := fun s : ℝ=>A.norm i q (v+s • w)
  have hν0 : ν 0=1 := by simpa [ν] using hnorm
  have hvline := affineHasDerivAt v w 0
  have hν : DifferentiableAt ℝ ν 0 := by
    have h := (A.normSlitSmooth i q v hqt hvt).differentiableAt (by simp)
    have hline : DifferentiableAt ℝ p 0 := hp.contDiffAt.differentiableAt (by simp)
    rw [←hp0] at h
    exact h.comp 0 hline
  let a := deriv ν 0
  have hνd : HasDerivAt ν a 0 := hν.hasDerivAt
  have hRaw := (hνd.inv (by rw [hν0];norm_num)).smul hvline
  have hvel : (fun s=>abstractStateVelocity A i (c s))=ᶠ[nhds 0]
      (fun s=> (ν s)⁻¹ • (v+s • w)) := by
    filter_upwards [hnear] with s hs
    exact congrArg Prod.snd (abstractActualVariableNormalizedStateCoordinate A i z (p s) hs).2
  change HasDerivAt (fun s : ℝ=>(ν s)⁻¹ • (v+s • w)) _ 0 at hRaw
  have hD := hRaw.congr_of_eventuallyEq hvel
  change HasDerivAt (fun s=>abstractStateVelocity A i (c s))
    ((ν 0)⁻¹ • w+(-a/(ν 0)^2) • (v+(0:ℝ) • w)) 0 at hD
  have hDvalue : (ν 0)⁻¹ • w+(-a/(ν 0)^2) • (v+(0:ℝ) • w)=(-a) • v+w := by
    rw [hν0]
    simp [add_comm]
  rw [hDvalue] at hD
  have hDer : deriv (fun s=>abstractStateVelocity A i (c s)) 0=(-a) • v+w :=
    hD.deriv
  have hUnit : ∀ᶠ s in nhds 0,A.norm i q (abstractStateVelocity A i (c s))=1 := by
    filter_upwards [hnear] with s hs
    have hcBase : abstractUnitStateBase A (c s)=(A.chart i).symm (p s).1 :=
      (abstractActualVariableNormalizedStateCoordinate A i z (p s) hs).1
    have hSrc : abstractUnitStateBase A (c s)∈(A.chart i).source := by
      rw [hcBase]
      exact (A.chart i).map_target hs.1
    have h := abstractAtlasUnitCoordinateNorm A i (c s) hSrc
    have hqC : abstractStatePosition A i (c s)=q := by
      change A.chart i (abstractUnitStateBase A (c s))=q
      rw [hcBase,(A.chart i).right_inv hs.1]
    rwa [hqC] at h
  have hV0 : abstractStateVelocity A i (c 0)=v := by rw [hc0]
  have hVne : abstractStateVelocity A i (c 0)≠0 := by
    rw [hV0]
    exact hvt
  have hNormal := abstractActualUnitCurveDerivativeNormal A i q hqt
    (fun s=>abstractStateVelocity A i (c s)) 0 _ hD hVne hUnit
  change bilinear (gMatrix (abstractAtlasEnergy A i) q (abstractStateVelocity A i (c 0)))
    (abstractStateVelocity A i (c 0)) ((-a) • v+w)=0 at hNormal
  have hw' : bilinear (gMatrix (abstractAtlasEnergy A i) q v) v w=0 := hw
  rw [hV0,bilinearAddSecond,bilinearSmulSecondActual,hw',add_zero] at hNormal
  have hpos := A.strongConvex i q v v hqt hvt hvt
  have ha : a=0 := by have he := (mul_eq_zero.mp hNormal).resolve_right hpos.ne';linarith
  have hInitial : deriv (fun r=>abstractTangentCoordinateVelocity A i (J r)) 0=w := by
    rw [hJd,hDer,ha,neg_zero,zero_smul,zero_add]
  have hTerminal : abstractNormalJacobiZeroAt A (fun t=>G.flow t (c 0)) J T := by
    intro j hj
    have hJcoord := abstractActualInitialJacobiCoordinate A G c hc j T hj
    have hFamily := abstractActualInitialFamilyAtTime A G c hc T
    have hDeriv := ((hFamily.2 j hj).differentiableAt_one.hasDerivAt).fst
    have hNear : (fun s=>abstractStatePosition A j (G.flow T (c s)))=ᶠ[nhds 0]
        (fun _=>abstractStatePosition A j (G.flow T (c 0))) := by
      filter_upwards [hbase] with s hs
      change A.chart j (abstractUnitStateBase A (G.flow T (c s)))=
        A.chart j (abstractUnitStateBase A (G.flow T (c 0)))
      rw [hEnd (c s) (hs.trans (congrArg (abstractUnitStateBase A) hc0)),hc0]
    have hZero : deriv (fun s=>abstractStatePosition A j (G.flow T (c s))) 0=0 := by
      rw [hNear.deriv_eq];simp
    rw [hJcoord]
    change (deriv (fun s=>abstractStatePhaseCoordinates A j (G.flow T (c s))) 0).1=0
    have hDerivD := HasFDerivAt.hasDerivAt hDeriv
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.one_apply, one_smul, ContinuousLinearMap.coe_fst'] using
      hDerivD.deriv.symm.trans hZero
  rw [hc0] at hJ hzero hTerminal
  exact ⟨J,hJ,hzero,hInitial,hTerminal⟩

end
end HomogeneousRanders
