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

theorem abstractActualNonzeroAngularJacobiExists
    (z : AbstractManifoldUnitState A) (i : I)
    (hi : abstractUnitStateBase A z∈(A.chart i).source) (w : Vec (Fin n)) (hw0 : w≠0)
    (hw : bilinear (gMatrix (abstractAtlasEnergy A i) (abstractStatePosition A i z)
      (abstractStateVelocity A i z)) (abstractStateVelocity A i z) w=0) :
    ∃ J : ℝ→AbstractManifoldTangent A,
      AbstractAtlasNormalJacobi A (fun t=>G.flow t z) J ∧
      abstractNormalJacobiZeroAt A (fun t=>G.flow t z) J 0 ∧
      ∃ s,¬abstractNormalJacobiZeroAt A (fun t=>G.flow t z) J s := by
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
    have hp' : abstractStatePhaseCoordinates A i (c 0)=(q,v) := by
      calc
        abstractStatePhaseCoordinates A i (c 0) =
          ((p 0).1,(A.norm i (p 0).1 (p 0).2)⁻¹ • (p 0).2) := hC0.2
        _ = (q,v) := by rw [hp0,hnorm,inv_one,one_smul]
    have hpos : abstractStatePosition A i (c 0)=q := congrArg Prod.fst hp'
    have hvel0 : abstractStateVelocity A i (c 0)=v := congrArg Prod.snd hp'
    exact abstractUnitStateChartCoordinatesUnique A i (c 0) z hbase hi hpos hvel0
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
  have hD := hRaw.congr_of_eventuallyEq hvel
  have hDer : deriv (fun s=>abstractStateVelocity A i (c s)) 0=(-a) • v+w := by
    rw [hD.deriv]
    change (ν 0)⁻¹ • w + (-a / ν 0 ^ 2) • (v + 0 • w)=(-a) • v+w
    simp [hν0,add_comm]
  have hnonzero : deriv (fun s=>abstractStateVelocity A i (c s)) 0≠0 := by
    intro hz
    rw [hDer] at hz
    have hb : bilinear (gMatrix (abstractAtlasEnergy A i) q v) v ((-a) • v+w)=
        bilinear (gMatrix (abstractAtlasEnergy A i) q v) v 0 :=
      congrArg (fun u=>bilinear (gMatrix (abstractAtlasEnergy A i) q v) v u) hz
    rw [bilinearAddSecond,bilinearSmulSecondActual,hw] at hb
    have hvv := A.strongConvex i q v v hqt hvt hvt
    have hh : (-a)*bilinear (gMatrix (abstractAtlasEnergy A i) q v) v v=0 := by simpa [bilinear] using hb
    have ha : a=0 := by have he := (mul_eq_zero.mp hh).resolve_right hvv.ne';linarith
    rw [ha,neg_zero,zero_smul,zero_add] at hz
    exact hw0 hz
  have hJnz : ∃ s,¬abstractNormalJacobiZeroAt A (fun t=>G.flow t (c 0)) J s := by
    by_contra! hall
    let j := fun r=>abstractTangentCoordinateVelocity A i (J r)
    have hnear : ∀ᶠ t in nhds 0,abstractUnitStateBase A (G.flow t (c 0))∈(A.chart i).source :=
      ((abstractUnitStateBaseContinuous A).continuousAt.comp (abstractAtlasCompleteFlowContinuous A G (c 0)).continuousAt).eventually
        ((A.chart i).open_source.mem_nhds h0i)
    have he : j=ᶠ[nhds 0] (fun _=>0) := by
      filter_upwards [hnear] with t ht
      exact hall t i ht
    have hz : deriv j 0=0 := by rw [he.deriv_eq];simp
    exact hnonzero (hJd.symm.trans hz)
  rw [hc0] at hJ hzero hJnz
  exact ⟨J,hJ,hzero,hJnz⟩

theorem abstractActualNonzeroAngularJacobiAtAnyState (hn : 2≤n)
    (z : AbstractManifoldUnitState A) :
    ∃ J : ℝ→AbstractManifoldTangent A,AbstractAtlasNormalJacobi A (fun t=>G.flow t z) J ∧
      abstractNormalJacobiZeroAt A (fun t=>G.flow t z) J 0 ∧
      ∃ s,¬abstractNormalJacobiZeroAt A (fun t=>G.flow t z) J s := by
  obtain ⟨i,hi⟩ := A.cover (abstractUnitStateBase A z)
  let q := abstractStatePosition A i z
  let v := abstractStateVelocity A i z
  obtain ⟨hq,hv⟩ := abstractUnitStateSlit A i z hi
  obtain ⟨w,hw0,hw⟩ := positiveNormalExists hn (gMatrix (abstractAtlasEnergy A i) q v) v hv
    (fun u hu=>A.strongConvex i q v u hq hv hu)
  exact abstractActualNonzeroAngularJacobiExists A G z i hi w hw0 hw

theorem abstractActualScalarConjugateIff (hn : 2≤n) (hK : AbstractAtlasScalarFlag A)
    (z : AbstractManifoldUnitState A) :
    ∃ f fp g gp : ℝ→ℝ,
      let κ := fun t=>abstractActualStateScalar A (G.flow t z)
      f 0=1 ∧ fp 0=0 ∧ g 0=0 ∧ gp 0=1 ∧
      (∀ t,HasDerivAt f (fp t) t) ∧ (∀ t,HasDerivAt fp (-κ t*f t) t) ∧
      (∀ t,HasDerivAt g (gp t) t) ∧ (∀ t,HasDerivAt gp (-κ t*g t) t) ∧
      (∀ t,f t*gp t-fp t*g t=1) ∧
      ∀ t,AbstractAtlasConjugateAt A (fun r=>G.flow r z) t↔g t=0 := by
  let κ := fun t=>abstractActualStateScalar A (G.flow t z)
  have hκ := (abstractActualScalarAlongFlowSmooth A G hn hK z).continuous
  obtain ⟨f,fp,g,gp,hf0,hfp0,hg0,hgp0,hf,hfp,hg,hgp,hW⟩ := actualGlobalScalarJacobiFundamentalPair κ hκ
  exact ⟨f,fp,g,gp,hf0,hfp0,hg0,hgp0,hf,hfp,hg,hgp,hW,
    abstractAtlasScalarConjugateIff A (fun t=>G.flow t z) (abstractAtlasCompleteFlowGlobalGeodesic A G z)
      κ f fp g gp (abstractActualScalarAlongCompleteFlow A G hn hK z) hf0 hfp0 hg0 hgp0 hf hfp hg hgp hW
      (abstractActualNonzeroAngularJacobiAtAnyState A G hn z)⟩

end
end HomogeneousRanders
