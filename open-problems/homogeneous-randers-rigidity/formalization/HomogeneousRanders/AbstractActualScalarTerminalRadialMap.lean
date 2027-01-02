import HomogeneousRanders.AbstractActualNonconjugateRadialInverse
import HomogeneousRanders.AbstractActualConjugateEndpointDifferential

/-! The terminal velocity map at a true common scalar conjugate
time is extended radially between the actual tangent gauges.
The extension preserves the radial gauge, and its differential
is injective: the radial component vanishes by the gauge identity,
then the terminal Jacobi derivative detects the angular component.
This proves local surjectivity without assuming topological
invariance of domain or reverse Finsler reversibility. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
  (i : I) (q : (A.chart i).target)
  (u₀ : AbstractGaugeUnit (abstractAtlasGauge A i q))
  (j : I) (p : (A.chart j).target) (T : ℝ)

def abstractActualScalarTerminalVelocity (w : Vec (Fin n)) : Vec (Fin n) :=
  abstractStateVelocity A j (G.flow T (abstractActualRadialInitial A i q u₀ w))

def abstractActualScalarTerminalRadialMap (w : Vec (Fin n)) : Vec (Fin n) :=
  (abstractAtlasGauge A i q).N w • abstractActualScalarTerminalVelocity A G i q u₀ j T w

variable (hEndpoint : ∀ w : Vec (Fin n),w≠0→
  abstractUnitStateBase A (G.flow T (abstractActualRadialInitial A i q u₀ w))=(A.chart j).symm p.val)

include hEndpoint

theorem abstractActualScalarTerminalVelocityUnit (w : Vec (Fin n)) (hw : w≠0) :
    (abstractAtlasGauge A j p).N (abstractActualScalarTerminalVelocity A G i q u₀ j T w)=1 := by
  have h := abstractAtlasUnitCoordinateNorm A j (G.flow T (abstractActualRadialInitial A i q u₀ w))
    (by rw [hEndpoint w hw];exact (A.chart j).map_target p.property)
  unfold abstractStatePosition at h
  rw [hEndpoint w hw,(A.chart j).right_inv p.property] at h
  change A.norm j p.val (abstractStateVelocity A j
    (G.flow T (abstractActualRadialInitial A i q u₀ w))) = 1
  exact h

theorem abstractActualScalarTerminalRadialGauge (w : Vec (Fin n)) (hw : w≠0) :
    (abstractAtlasGauge A j p).N (abstractActualScalarTerminalRadialMap A G i q u₀ j T w)=
      (abstractAtlasGauge A i q).N w := by
  unfold abstractActualScalarTerminalRadialMap
  rw [(abstractAtlasGauge A j p).homogeneousN _ _ ((abstractAtlasGauge A i q).positiveN w hw),
    abstractActualScalarTerminalVelocityUnit A G i q u₀ j p T hEndpoint w hw,mul_one]

theorem abstractActualScalarTerminalVelocityC1 (w : Vec (Fin n)) (hw : w≠0) :
    ContDiffAt ℝ 1 (abstractActualScalarTerminalVelocity A G i q u₀ j T) w := by
  let c := abstractActualRadialInitial A i q u₀
  let x := c w
  have hi : abstractUnitStateBase A x∈(A.chart i).source := by
    rw [abstractActualRadialInitialBase];exact (A.chart i).map_target q.property
  have hj : abstractUnitStateBase A (G.flow T x)∈(A.chart j).source := by
    change abstractUnitStateBase A (G.flow T (abstractActualRadialInitial A i q u₀ w)) ∈ _
    rw [hEndpoint w hw];exact (A.chart j).map_target p.property
  obtain ⟨H,hH,hEq⟩ := abstractActualJointTimeChart A G T x i j hi hj
  have hcm := abstractActualRadialInitialContinuousAt A i q u₀ w hw
  have hB := (abstractActualRadialInitialSmoothChart A i q u₀ w hw i
    ((A.chart i).map_target q.property)).of_le (by simp : (1:WithTop ℕ∞)≤∞)
  have hmap : ContinuousAt (fun z : Vec (Fin n) => (c z,T)) w :=
    hcm.prodMk continuous_const.continuousAt
  have hNear := hmap.eventually hEq
  have hMapC : ContDiffAt ℝ 1 (fun z : Vec (Fin n) =>
      (abstractStatePhaseCoordinates A i (c z),T)) w :=
    hB.prodMk contDiffAt_const
  have hComp := hH.comp w hMapC
  apply (contDiffAt_snd.comp w hComp).congr_of_eventuallyEq
  filter_upwards [hNear] with z hz
  exact congrArg Prod.snd hz.2

theorem abstractActualScalarTerminalRadialC1 (w : Vec (Fin n)) (hw : w≠0) :
    ContDiffAt ℝ 1 (abstractActualScalarTerminalRadialMap A G i q u₀ j T) w := by
  have hN : ContDiffAt ℝ ∞ (abstractAtlasGauge A i q).N w :=
    (A.normSlitSmooth i q.val w q.property hw).comp w
      (by fun_prop : ContDiffAt ℝ ∞ (fun z : Vec (Fin n)=>(q.val,z)) w)
  exact (hN.of_le (by simp)).smul (abstractActualScalarTerminalVelocityC1 A G i q u₀ j p T hEndpoint w hw)

theorem abstractActualScalarTerminalRadialDerivativeInjective
    (hn : 2≤n) (hK : AbstractAtlasScalarFlag A)
    (hConj : ∀ w : Vec (Fin n),w≠0→AbstractAtlasConjugateAt A
      (fun r=>G.flow r (abstractActualRadialInitial A i q u₀ w)) T)
    (w : Vec (Fin n)) (hw : w≠0) :
    Injective (fderiv ℝ (abstractActualScalarTerminalRadialMap A G i q u₀ j T) w) := by
  let N := abstractAtlasGauge A i q
  let P := abstractAtlasGauge A j p
  let U := abstractActualScalarTerminalVelocity A G i q u₀ j T
  let R := abstractActualScalarTerminalRadialMap A G i q u₀ j T
  have hN : ContDiffAt ℝ ∞ N.N w :=
    (A.normSlitSmooth i q.val w q.property hw).comp w
      (by fun_prop : ContDiffAt ℝ ∞ (fun z : Vec (Fin n)=>(q.val,z)) w)
  have hU : ContDiffAt ℝ 1 U w :=
    abstractActualScalarTerminalVelocityC1 A G i q u₀ j p T hEndpoint w hw
  have hR : ContDiffAt ℝ 1 R w :=
    abstractActualScalarTerminalRadialC1 A G i q u₀ j p T hEndpoint w hw
  have hRw : R w≠0 := by
    intro he
    have h : P.N (R w) = N.N w :=
      abstractActualScalarTerminalRadialGauge A G i q u₀ j p T hEndpoint w hw
    rw [he,P.zeroN] at h
    exact (ne_of_gt (N.positiveN w hw)) h.symm
  have hP : ContDiffAt ℝ ∞ P.N (R w) :=
    (A.normSlitSmooth j p.val (R w) p.property hRw).comp (R w)
      (by fun_prop : ContDiffAt ℝ ∞ (fun z : Vec (Fin n)=>(p.val,z)) (R w))
  have he : P.N∘R=ᶠ[nhds w] N.N := by
    filter_upwards [continuousAt_id.eventually_ne hw] with z hz
    exact abstractActualScalarTerminalRadialGauge A G i q u₀ j p T hEndpoint z hz
  have hcomp : fderiv ℝ (P.N ∘ R) w =
      (fderiv ℝ P.N (R w)).comp (fderiv ℝ R w) :=
    ((hP.differentiableAt (by simp)).hasFDerivAt.comp w
      (hR.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [he.fderiv_eq] at hcomp
  have hi : ∀ b,fderiv ℝ R w b=0→b=0 := by
    intro b hb
    have hNb : fderiv ℝ N.N w b =
        fderiv ℝ P.N (R w) (fderiv ℝ R w b) :=
      congrArg (fun L : Vec (Fin n)→L[ℝ]ℝ=>L b) hcomp
    have hN0 : fderiv ℝ N.N w b=0 := by
      rw [hNb,hb,map_zero]
    let c := fun r : ℝ=>abstractActualRadialInitial A i q u₀ (w+r • b)
    let line : ℝ → Vec (Fin n) := fun r=>w+r • b
    have hl : HasDerivAt line b 0 := affineHasDerivAt w b 0
    have hl0 : line 0 = w := by simp [line]
    have hnd : HasDerivAt (N.N ∘ line) (fderiv ℝ N.N w b) 0 :=
      (hN.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl hl0.symm
    have hud : HasDerivAt (U ∘ line) (fderiv ℝ U w b) 0 :=
      (hU.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl hl0.symm
    have hrd : HasDerivAt (R ∘ line) (fderiv ℝ R w b) 0 :=
      (hR.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl hl0.symm
    have hProduct := hnd.fun_smul hud
    have hProduct' : HasDerivAt (R ∘ line)
        (fderiv ℝ N.N w b • U w+N.N w • fderiv ℝ U w b) 0 := by
      change HasDerivAt (fun r=>N.N (line r) • U (line r)) _ 0
      simpa only [Function.comp_apply,hl0,add_comm] using hProduct
    have hEq := hrd.unique hProduct'
    rw [hb,hN0,zero_smul,zero_add] at hEq
    have hUb : fderiv ℝ U w b=0 :=
      (smul_eq_zero.mp hEq.symm).resolve_left (ne_of_gt (N.positiveN w hw))
    have hc := abstractActualRadialAffineInitialFamily A i q u₀ w b hw
    have hbase := abstractActualRadialAffineFixedBase A i q u₀ w b
    have hc0 : c 0=abstractActualRadialInitial A i q u₀ w := by simp [c]
    have hji : abstractUnitStateBase A (G.flow 0 (c 0))∈(A.chart i).source := by
      rw [G.initial,hc0,abstractActualRadialInitialBase];exact (A.chart i).map_target q.property
    have hj : abstractUnitStateBase A (G.flow T (c 0))∈(A.chart j).source := by
      rw [hc0,hEndpoint w hw];exact (A.chart j).map_target p.property
    have h := abstractActualConjugateEndpointDifferential A G hn hK c hc hbase
      (fun _=>T) (differentiableAt_const T) (by simpa only [hc0] using hConj w hw) i j hji hj
    have hu0 : deriv (fun r=>abstractStateVelocity A j (G.flow T (c r))) 0=0 := by
      change deriv (U ∘ line) 0=0
      rw [hud.deriv,hUb]
    have hInit := h.2.2 (by simp) hu0
    rw [abstractActualRadialInitialVelocityDerivative A i q u₀ w b hw hN0] at hInit
    exact (smul_eq_zero.mp hInit).resolve_left (inv_ne_zero (N.positiveN w hw).ne')
  intro b c h
  exact sub_eq_zero.mp (hi (b-c) (by rw [map_sub,h,sub_self]))

end
end HomogeneousRanders
