import HomogeneousRanders.AbstractTerminalChartIFT

/-! The general constant-flag geometric/topological reduction.
Its remaining inputs are the actual local coordinate differential
identities of a complete Finsler exponential and the backward
geodesic identity. It no longer asks for a common endpoint, a
bijective terminal map, local-homeomorphic exponential, compact
target or spherical topology as premises. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
variable {n : ℕ} {X : Type*} [TopologicalSpace X]

def AbstractConstantFlagInteriorChartData
    (G : CollapseGauge n) (exp : Vec (Fin n)→X) : Prop :=
  ∀ w,G.N w<Real.pi→∃ e : OpenPartialHomeomorph X (Vec (Fin n)),
    exp w∈e.source ∧ ContinuousAt exp w ∧ ContDiffAt ℝ 1 (e∘exp) w ∧
    ((w=0 ∧ fderiv ℝ (e∘exp) w=ContinuousLinearMap.id ℝ (Vec (Fin n))) ∨
    (w≠0 ∧ ∃ s sp : ℝ→ℝ,(∀ t,HasDerivAt s (sp t) t) ∧
      (∀ t,HasDerivAt sp (-s t) t) ∧ s 0=0 ∧ sp 0=1 ∧
      ∃ A P : Vec (Fin n)→L[ℝ]Vec (Fin n),
      ∃ a ℓ : Vec (Fin n)→L[ℝ]ℝ,∃ v : Vec (Fin n),
      (∀ z,fderiv ℝ (e∘exp) w z=a z • v+s (G.N w) • P (A z)) ∧
      ℓ v=1 ∧ (∀ z,ℓ (P (A z))=0) ∧ Injective P ∧
      (∀ z,a z=0→A z=0→z=0)))

theorem abstractConstantFlagInteriorChartLocal [T2Space X]
    (G : CollapseGauge n) (exp : Vec (Fin n)→X)
    (h : AbstractConstantFlagInteriorChartData G exp) :
    IsLocalHomeomorphOn exp {v | G.N v<Real.pi} := by
  apply abstractTargetChartFullLocalHomeomorph exp G Real.pi
  intro w hw
  obtain ⟨e,he,hc,hs,hD⟩ := h w hw
  refine ⟨e,he,hc,hs,?_⟩
  rcases hD with ⟨h0,hId⟩|⟨hn,s,sp,hds,hdsp,h0,h1,A,P,a,ℓ,v,hEq,hl,hnorm,hP,hdec⟩
  · rw [hId]
    exact fun _ _ he=>he
  · exact abstractConstantFlagRadialInjective (G.N w) (G.positiveN w hn) hw
      s sp hds hdsp h0 h1 _ A P a ℓ v hEq hl hnorm hP hdec

def abstractAngularEndpointMap (G : CollapseGauge n) (exp : Vec (Fin n)→X)
    (v : Vec (Fin n)) : X :=
  exp ((Real.pi/G.N v) • v)

theorem abstractAngularEndpointBoundaryCommon [T2Space X] (hn : 2≤n)
    (G : CollapseGauge n) (exp : Vec (Fin n)→X)
    (hAngular : AbstractConstantAngularEndpointData (abstractAngularEndpointMap G exp))
    (hChart : ∀ x : X,∃ e : OpenPartialHomeomorph X (Vec (Fin n)),x∈e.source) :
    ∀ v w : CollapseGaugeDisk G Real.pi,G.N v.val=Real.pi→G.N w.val=Real.pi→
      exp v.val=exp w.val := by
  obtain ⟨z,hz⟩ := abstractConstantAngularEndpointCommon hn _ hAngular hChart
  intro v w hv hw
  have hv0 : v.val≠0 := by intro h;rw [h,G.zeroN] at hv;linarith [Real.pi_pos]
  have hw0 : w.val≠0 := by intro h;rw [h,G.zeroN] at hw;linarith [Real.pi_pos]
  have ha := hz v.val hv0
  have hb := hz w.val hw0
  unfold abstractAngularEndpointMap at ha hb
  rw [hv,div_self Real.pi_ne_zero,one_smul] at ha
  rw [hw,div_self Real.pi_ne_zero,one_smul] at hb
  exact ha.trans hb.symm

/-- At zero the reverse exponential has derivative identity in its
actual target chart. The inverse theorem yields an open embedding
on a small true gauge ball, using coercivity to shrink the chart. -/
theorem abstractReverseExponentialGaugeChart [T2Space X] (hn : 1≤n)
    (H : CollapseGauge n) (R : Vec (Fin n)→X)
    (e : OpenPartialHomeomorph X (Vec (Fin n))) (he : R 0∈e.source)
    (hc : ContinuousAt R 0) (hs : ContDiffAt ℝ 1 (e∘R) 0)
    (hD : fderiv ℝ (e∘R) 0=ContinuousLinearMap.id ℝ (Vec (Fin n))) :
    ∃ ε : ℝ,0<ε ∧ IsOpenEmbedding ({w : Vec (Fin n) | H.N w<ε}.restrict R) := by
  have hi : Injective (fderiv ℝ (e∘R) 0) := by rw [hD];exact fun _ _ h=>h
  obtain ⟨W,h0,hWo,hE⟩ := abstractTargetChartInverse R 0 e he hc hs hi
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hWo.mem_nhds h0)
  obtain ⟨a,ha,hCo⟩ := abstractGaugeCoercive hn H
  let ε := a*r
  have hε : 0<ε := mul_pos ha hr
  let V := {w : Vec (Fin n) | H.N w<ε}
  have hVo : IsOpen V := isOpen_lt H.continuousN continuous_const
  have hVW : V⊆W := by
    intro w hw
    apply hsub
    rw [Metric.mem_ball,dist_zero_right]
    have h := (hCo w).trans_lt hw
    exact (mul_lt_mul_iff_right₀ ha).mp h
  exact ⟨ε,hε,hE.comp
    ⟨IsEmbedding.inclusion hVW,by rw [Set.range_inclusion];exact isOpen_induced hVo⟩⟩

variable [T2Space X]
structure AbstractConstantFlagExponentialGeometry (G H : CollapseGauge n) where
  exp : Vec (Fin n)→X
  reverseExp : Vec (Fin n)→X
  continuousDisk : ContinuousOn exp {v | G.N v≤Real.pi}
  chartCover : ∀ x : X,∃ e : OpenPartialHomeomorph X (Vec (Fin n)),x∈e.source
  angular : AbstractConstantAngularEndpointData (abstractAngularEndpointMap G exp)
  interior : AbstractConstantFlagInteriorChartData G exp
  reverseChart : ∃ e : OpenPartialHomeomorph X (Vec (Fin n)),
    reverseExp 0∈e.source ∧ ContinuousAt reverseExp 0 ∧
      ContDiffAt ℝ 1 (e∘reverseExp) 0 ∧
      fderiv ℝ (e∘reverseExp) 0=ContinuousLinearMap.id ℝ (Vec (Fin n))
  terminal : AbstractGaugeUnit G→AbstractGaugeUnit H
  terminalAngular : AbstractTerminalAngularChartData G H terminal
  backwardUnique : Injective terminal
  reverseIdentity : ∀ (v : CollapseGaugeDisk G Real.pi) (hv : 0<G.N v.val),
    exp v.val=reverseExp (abstractGaugeComplement G H Real.pi terminal v hv)

theorem abstractConstantFlagUniversalSphere [SimplyConnectedSpace X]
    (hn : 2≤n) (G H : CollapseGauge n)
    (P : AbstractConstantFlagExponentialGeometry (X:=X) G H) :
    Nonempty (RoundSphereType n ≃ₜ X) := by
  have _hB := abstractAngularEndpointBoundaryCommon hn G P.exp P.angular P.chartCover
  have hInt := abstractConstantFlagInteriorChartLocal G P.exp P.interior
  obtain ⟨e,he,hc,hs,hD⟩ := P.reverseChart
  obtain ⟨ε,hε,hRO⟩ := abstractReverseExponentialGaugeChart (by omega : 1≤n) H P.reverseExp e he hc hs hD
  have hTerm := abstractTerminalAngularLocalHomeomorph G H P.terminal P.terminalAngular
  have hBij := abstractTerminalIndicatrixBijective hn G H P.terminal hTerm P.backwardUnique
  exact abstractSimplyConnectedCoverSphere G Real.pi P.exp hn Real.pi_pos P.continuousDisk
    hInt H ε hε P.reverseExp hRO P.terminal hBij P.reverseIdentity

end
end HomogeneousRanders
