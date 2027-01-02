import HomogeneousRanders.AbstractActualNonzeroAngularJacobi

/-! The actual first positive conjugate time of the genuine abstract
complete flow is locally C¹ in actual slit chart initial parameters
where it exists. The implicit root is the actual first conjugate
root, not a freely chosen local zero. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))

theorem abstractActualScalarAngleConjugateIff (hn : 2≤n) (hK : AbstractAtlasScalarFlag A)
    (z : AbstractManifoldUnitState A) (θ : ℝ→ℝ) (hθ0 : θ 0=0)
    (hθ : ∀ t,HasDerivAt θ (scalarJacobiAngleField (fun r=>abstractActualStateScalar A (G.flow r z)) t (θ t)) t) :
    ∀ t,AbstractAtlasConjugateAt A (fun r=>G.flow r z) t↔Real.sin (θ t)=0 := by
  let κ := fun t=>abstractActualStateScalar A (G.flow t z)
  have hκ := (abstractActualScalarAlongFlowSmooth A G hn hK z).continuous
  obtain ⟨f,fp,hf0,hfp0,hf,hfp⟩ := scalarJacobiAngleSolution κ hκ (Real.pi/2)
  simp at hf0 hfp0
  let g := fun t=>scalarJacobiAmplitude κ θ t*Real.sin (θ t)
  let gp := fun t=>scalarJacobiAmplitude κ θ t*Real.cos (θ t)
  obtain ⟨hg0,hgp0,hg,hgp⟩ := scalarAngleAmplitudeRegistered κ θ hκ hθ0 hθ
  change g 0=0 at hg0
  change gp 0=1 at hgp0
  have hW : ∀ r,f r*gp r-fp r*g r=1 := by
    intro r
    have h := scalarJacobiWronskian κ f g fp gp hf hg hfp hgp r
    rw [hf0,hfp0,hg0,hgp0] at h
    linarith
  intro t
  have h := abstractAtlasScalarConjugateIff A (fun r=>G.flow r z) (abstractAtlasCompleteFlowGlobalGeodesic A G z)
    κ f fp g gp (abstractActualScalarAlongCompleteFlow A G hn hK z) hf0 hfp0 hg0 hgp0 hf hfp hg hgp hW
    (abstractActualNonzeroAngularJacobiAtAnyState A G hn z) t
  rw [h]
  change scalarJacobiAmplitude κ θ t*Real.sin (θ t)=0 ↔ _
  exact mul_eq_zero.trans (or_iff_right (Real.exp_ne_zero _))

theorem abstractActualScalarFirstConjugateAnglePi
    (hn : 2≤n) (hK : AbstractAtlasScalarFlag A) (z : AbstractManifoldUnitState A)
    (θ : ℝ→ℝ) (hθ0 : θ 0=0)
    (hθ : ∀ t,HasDerivAt θ (scalarJacobiAngleField (fun r=>abstractActualStateScalar A (G.flow r z)) t (θ t)) t)
    (T : ℝ) : AbstractAtlasFirstConjugateAt A (fun r=>G.flow r z) T↔0<T ∧ θ T=Real.pi := by
  have h := abstractActualScalarAngleConjugateIff A G hn hK z θ hθ0 hθ
  unfold AbstractAtlasFirstConjugateAt
  simp only [h]
  exact scalarAngleFirstSineZeroIffPi _ θ (abstractActualScalarAlongFlowSmooth A G hn hK z).continuous hθ0 hθ T

theorem abstractActualFirstConjugateTimeLocal
    (hn : 2≤n) (hK : AbstractAtlasScalarFlag A) (i : I)
    (fallback : AbstractManifoldUnitState A) (p₀ : AbstractChartPhase n)
    (hp₀ : p₀∈abstractChartSlit A i) (T : ℝ)
    (hT : AbstractAtlasFirstConjugateAt A
      (fun r=>G.flow r (abstractActualVariableNormalizedState A i fallback p₀)) T) :
    ∃ τ : AbstractChartPhase n→ℝ,ContDiffAt ℝ 1 τ p₀ ∧ τ p₀=T ∧
      ∀ᶠ p in nhds p₀,AbstractAtlasFirstConjugateAt A
        (fun r=>G.flow r (abstractActualVariableNormalizedState A i fallback p)) (τ p) := by
  let c := abstractActualVariableNormalizedState A i fallback
  let K := abstractActualParametricScalar A G i fallback
  let R := T+1
  have hR : 0<R := by dsimp [R];linarith [hT.1]
  have hTR : T<R := by dsimp [R];linarith
  obtain ⟨ε,hε,hεsub⟩ := Metric.mem_nhds_iff.mp ((abstractChartSlitOpen A i).mem_nhds hp₀)
  let δ := ε/2
  have hδ : 0<δ := by dsimp [δ];positivity
  have hδsub : Metric.closedBall p₀ δ⊆abstractChartSlit A i := by
    intro p hp
    apply hεsub
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hp).trans_lt (by dsimp [δ];linarith))
  have hKS : ∀ p∈Icc (-R) R ×ˢ Metric.closedBall p₀ δ,ContDiffAt ℝ ∞ K p := by
    intro p hp
    exact abstractActualParametricScalarSmooth A G hn hK i fallback p (hδsub hp.2)
  let κ := fun t=>K (t,p₀)
  have hκ : Continuous κ := (abstractActualScalarAlongFlowSmooth A G hn hK (c p₀)).continuous
  obtain ⟨θ,hθ0,hθ⟩ := scalarJacobiAngleGlobal κ hκ 0
  have hπ := (abstractActualScalarFirstConjugateAnglePi A G hn hK (c p₀) θ hθ0 hθ T).mp hT
  obtain ⟨τ,hτ,hτ0,hFam⟩ := abstractLocalScalarFirstRoot K p₀ δ R T hδ hT.1 hTR hKS θ hθ0
    (fun t ht=>hθ t) hπ.2
  refine ⟨τ,hτ,hτ0,?_⟩
  filter_upwards [hFam] with p hp
  obtain ⟨ψ,hψ0,hψ,hτpos,hτR,hzero,hNo⟩ := hp
  let κp := fun t=>K (t,p)
  have hκp : Continuous κp := (abstractActualScalarAlongFlowSmooth A G hn hK (c p)).continuous
  obtain ⟨φ,hφ0,hφ⟩ := scalarJacobiAngleGlobal κp hκp 0
  obtain ⟨r,hr,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0,⟨by linarith,hR.le⟩⟩ : (Icc (-R) R).Nonempty) hκp.abs.continuousOn
  let B : NNReal := ⟨|κp r|,abs_nonneg _⟩
  have hB : ∀ t∈Icc (-R) R,|κp t|≤(B:ℝ) := fun t ht=>hmax ht
  have huniq := ODE_solution_unique_of_mem_Ioo (v:=scalarJacobiAngleField κp) (s:=fun _=>(univ:Set ℝ))
    (fun t ht=>(scalarJacobiAngleFieldLipschitz κp t B (hB t ⟨ht.1.le,ht.2.le⟩)).lipschitzOnWith)
    (show (0:ℝ)∈Ioo (-R) R from ⟨by linarith,hR⟩)
    (fun t ht=>⟨hφ t,mem_univ _⟩) (fun t ht=>⟨hψ t ht,mem_univ _⟩) (hφ0.trans hψ0.symm)
  have hconj := abstractActualScalarAngleConjugateIff A G hn hK (c p) φ hφ0 hφ
  refine ⟨hτpos, (hconj (τ p)).mpr ?_,?_⟩
  · rw [huniq ⟨by linarith,hτR⟩];exact hzero
  · intro t ht htτ hc
    have h0 := (hconj t).mp hc
    rw [huniq ⟨by linarith,htτ.trans hτR⟩] at h0
    exact hNo t ht htτ h0

end
end HomogeneousRanders
