import HomogeneousRanders.AbstractActualFirstTimeLocallyConstant

/-! At a fixed positive time, genuine first conjugacy is locally a
closed pi-level of a continuous actual scalar Jacobi angle in real
initial chart parameters, even at parameters not themselves roots. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))

theorem abstractActualFirstTimeLocalLevel
    (hn : 2≤n) (hK : AbstractAtlasScalarFlag A) (i : I)
    (fallback : AbstractManifoldUnitState A) (p₀ : AbstractChartPhase n)
    (hp₀ : p₀∈abstractChartSlit A i) (T : ℝ) (hT : 0<T) :
    ∃ F : AbstractChartPhase n→ℝ,ContDiffAt ℝ 1 F p₀ ∧
      ∀ᶠ p in nhds p₀,AbstractAtlasFirstConjugateAt A
        (fun r=>G.flow r (abstractActualVariableNormalizedState A i fallback p)) T↔F p=Real.pi := by
  let c := abstractActualVariableNormalizedState A i fallback
  let K := abstractActualParametricScalar A G i fallback
  let R := T+1
  have hR : 0<R := by dsimp [R];linarith
  have hTR : T∈Ioo (-R) R := ⟨by dsimp [R];linarith,by dsimp [R];linarith⟩
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp ((abstractChartSlitOpen A i).mem_nhds hp₀)
  let δ := ε/2
  have hδ : 0<δ := by dsimp [δ];positivity
  have hδsub : Metric.closedBall p₀ δ⊆abstractChartSlit A i := by
    intro p hp
    apply hsub
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hp).trans_lt (by dsimp [δ];linarith))
  let C := Icc (-R) R ×ˢ Metric.closedBall p₀ δ
  have hC : IsCompact C := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨K',hK',hK'C,hEq⟩ := smoothCompactExtensionOfOpenLocal C hC K
    (fun p hp=>⟨K,by
      filter_upwards [continuous_snd.continuousAt.eventually
        ((abstractChartSlitOpen A i).mem_nhds (hδsub hp.2))] with w hw
      exact ⟨abstractActualParametricScalarSmooth A G hn hK i fallback w hw, fun _=>rfl⟩⟩)
  obtain ⟨Θ,hΘ,hFam⟩ := abstractScalarAngleParametricWindow K' hK' p₀ δ R hδ hR
  let F := fun p=>Θ (T,p)
  refine ⟨F,hΘ.contDiffAt.comp p₀ (contDiffAt_const.prodMk contDiffAt_id),?_⟩
  filter_upwards [Metric.closedBall_mem_nhds p₀ hδ] with p hp
  obtain ⟨θ,hθ0,hθ,hReg⟩ := hFam p hp
  let κ := fun t=>K (t,p)
  have hκ := (abstractActualScalarAlongFlowSmooth A G hn hK (c p)).continuous
  obtain ⟨φ,hφ0,hφ⟩ := scalarJacobiAngleGlobal κ hκ 0
  have hθ' : ∀ t∈Ioo (-R) R,HasDerivAt θ (scalarJacobiAngleField κ t (θ t)) t := by
    intro t ht
    have he := hEq (show (t,p)∈C from ⟨⟨ht.1.le,ht.2.le⟩,hp⟩)
    have hd := hθ t
    unfold scalarJacobiAngleField at hd ⊢
    change HasDerivAt θ (Real.cos (θ t)^2 + K (t,p)*Real.sin (θ t)^2) t
    rw [he]
    exact hd
  obtain ⟨r,hr,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0,⟨by linarith,hR.le⟩⟩ : (Icc (-R) R).Nonempty) hκ.abs.continuousOn
  let B : NNReal := ⟨|κ r|,abs_nonneg _⟩
  have hB : ∀ t∈Icc (-R) R,|κ t|≤(B:ℝ) := fun t ht=>hmax ht
  have huniq := ODE_solution_unique_of_mem_Ioo (v:=scalarJacobiAngleField κ) (s:=fun _=>(univ:Set ℝ))
    (fun t ht=>(scalarJacobiAngleFieldLipschitz κ t B (hB t ⟨ht.1.le,ht.2.le⟩)).lipschitzOnWith)
    (show (0:ℝ)∈Ioo (-R) R from ⟨by linarith,hR⟩)
    (fun t ht=>⟨hθ' t ht,mem_univ _⟩) (fun t ht=>⟨hφ t,mem_univ _⟩) (hθ0.trans hφ0.symm)
  have he : F p=φ T := (hReg T hTR).trans (huniq hTR)
  rw [he,abstractActualScalarFirstConjugateAnglePi A G hn hK (c p) φ hφ0 hφ T]
  exact ⟨fun h=>h.2,fun h=>⟨hT,h⟩⟩

end
end HomogeneousRanders
