import HomogeneousRanders.AbstractActualContactRadialFlow

/-! The true arbitrary atlas radial flow preserves the actual
Hilbert one-form. The base variation of a normalized initial
family is its actual Jacobi position. Its momentum is conserved
by the original Euler–Lagrange equation. Degree-one momentum
homogeneity supplies the same radial factor at both endpoints. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff BigOperators
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))

theorem abstractActualContactNormalizedAffineFamily
    (fallback : AbstractManifoldUnitState A) (i : I) (z u : ChartPhase n)
    (hz : z∈abstractChartSlit A i) :
    AbstractSmoothInitialFamily A (fun s : ℝ=>abstractActualVariableNormalizedState A i fallback (z+s • u)) := by
  let c := fun s : ℝ=>abstractActualVariableNormalizedState A i fallback (z+s • u)
  have hline : HasDerivAt (fun s : ℝ=>z+s • u) u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const u).const_add z
  have hc := abstractActualVariableNormalizedStateSmooth A i fallback z hz
  have hcc : ContinuousAt c 0 :=
    ContinuousAt.comp
      (f:=fun s : ℝ=>z+s • u)
      (g:=abstractActualVariableNormalizedState A i fallback)
      (by simpa only [zero_smul,add_zero] using hc.1) hline.continuousAt
  have hc0 : c 0=abstractActualVariableNormalizedState A i fallback z := by simp [c]
  have hi : abstractUnitStateBase A (c 0)∈(A.chart i).source := by
    rw [hc0,(abstractActualVariableNormalizedStateCoordinate A i fallback z hz).1]
    exact (A.chart i).map_target hz.1
  have hC : ContDiffAt ℝ ∞ (abstractStatePhaseCoordinates A i∘c) 0 :=
    ContDiffAt.comp
      (g:=abstractStatePhaseCoordinates A i∘abstractActualVariableNormalizedState A i fallback)
      (f:=fun s : ℝ=>z+s • u) 0
      (by simpa only [zero_smul,add_zero] using hc.2)
      (by fun_prop : ContDiffAt ℝ ∞ (fun s : ℝ=>z+s • u) 0)
  refine ⟨hcc,?_⟩
  intro j hj
  let w := abstractStatePhaseCoordinates A i (c 0)
  have hSlit := abstractUnitStateSlit A i (c 0) hi
  have hji : (A.chart i).symm w.1∈(A.chart j).source := by
    change (A.chart i).symm (A.chart i (abstractUnitStateBase A (c 0)))∈_
    rw [(A.chart i).left_inv hi];exact hj
  have hT := abstractTangentPhaseTransitionSmooth A i j w hSlit.1 hji
  have hBase := (abstractUnitStateBaseContinuous A).continuousAt.comp hcc
  have he : (abstractStatePhaseCoordinates A j∘c)=ᶠ[nhds 0]
      (abstractTangentPhaseTransition A i j∘abstractStatePhaseCoordinates A i∘c) := by
    filter_upwards [hBase.eventually ((A.chart i).open_source.mem_nhds hi),
      hBase.eventually ((A.chart j).open_source.mem_nhds hj)] with s hs ht
    exact abstractStatePhaseTransition A i j (c s) hs ht
  exact ((hT.comp 0 hC).congr_of_eventuallyEq he).of_le (by simp)

theorem abstractActualContactChartFlowHilbert
    (fallback : AbstractManifoldUnitState A) (i j : I) (t : ℝ)
    (z u : ChartPhase n) (hz : z∈abstractChartSlit A i)
    (hj : abstractActualContactRadialFlow A G t (abstractContactSlitChartWrite A i fallback z)∈
      abstractContactSlitChartImage A j) :
    actualChartHilbertCLM (abstractAtlasEnergy A i) z u=
      actualChartHilbertCLM (abstractAtlasEnergy A j) (abstractActualContactChartFlow A G fallback i j t z)
        (fderiv ℝ (abstractActualContactChartFlow A G fallback i j t) z u) := by
  let N := abstractActualVariableNormalizedState A i fallback
  let c := fun s : ℝ=>N (z+s • u)
  let x := N z
  let y := G.flow t x
  let r := A.norm i z.1 z.2
  have hr : 0<r := A.normPositive i z.1 z.2 hz.1 hz.2
  let H := abstractActualContactChartFlow A G fallback i j t
  have hc := abstractActualContactNormalizedAffineFamily A fallback i z u hz
  have hc0 : c 0=x := by simp [c,x]
  have hI : abstractUnitStateBase A (G.flow 0 (c 0))∈(A.chart i).source := by
    rw [G.initial,hc0,(abstractActualVariableNormalizedStateCoordinate A i fallback z hz).1]
    exact (A.chart i).map_target hz.1
  have hJ : abstractUnitStateBase A (G.flow t (c 0))∈(A.chart j).source := by
    rw [hc0];exact hj.1
  have hConserve := abstractActualVariationMomentumConstant A G c hc t
  rw [abstractActualVariationMomentumChart A G c j t hJ,abstractActualVariationMomentumChart A G c i 0 hI,
    abstractActualInitialJacobiCoordinate A G c hc j t hJ,
    abstractActualInitialJacobiCoordinate A G c hc i 0 hI,G.initial,hc0] at hConserve
  have hInit := (abstractActualVariableNormalizedStateCoordinate A i fallback z hz).2
  have hPos := congrArg Prod.fst hInit
  have hVel := congrArg Prod.snd hInit
  have hline : HasDerivAt (fun s : ℝ=>z+s • u) u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const u).const_add z
  have hnear : ∀ᶠ s in nhds (0:ℝ),z+s • u∈abstractChartSlit A i :=
    hline.continuousAt.eventually (by simpa using (abstractChartSlitOpen A i).mem_nhds hz)
  have hInitEq : (fun s=>abstractStatePosition A i (G.flow 0 (c s)))=ᶠ[nhds 0]
      (fun s=>z.1+s • u.1) := by
    filter_upwards [hnear] with s hs
    rw [G.initial]
    exact congrArg Prod.fst (abstractActualVariableNormalizedStateCoordinate A i fallback (z+s • u) hs).2
  have hInitD : HasDerivAt (fun s=>abstractStatePosition A i (G.flow 0 (c s)))
      (abstractActualInitialVariationPhase A G c i 0).1 0 :=
    (abstractActualInitialVariationHasDerivAt A G c hc i 0 hI).fst
  have hD0 : (abstractActualInitialVariationPhase A G c i 0).1=u.1 :=
    hInitD.unique ((affineHasDerivAt z.1 u.1 0).congr_of_eventuallyEq hInitEq)
  have hSmooth := abstractActualContactChartFlowSmooth A G fallback i j t z hz hj
  have hHF : HasFDerivAt H (fderiv ℝ H z) (z+(0:ℝ) • u) := by
    simpa only [zero_smul,add_zero] using (hSmooth.differentiableAt (by simp)).hasFDerivAt
  have hFull : HasDerivAt (fun s : ℝ=>H (z+s • u)) (fderiv ℝ H z u) 0 :=
    HasFDerivAt.comp_hasDerivAt
      (l:=H) (f:=fun s : ℝ=>z+s • u) 0 hHF hline
  have hDer : HasDerivAt (fun s=>abstractStatePosition A j (G.flow t (c s)))
      (fderiv ℝ H z u).1 0 := hFull.fst
  have hOutputD : HasDerivAt (fun s=>abstractStatePosition A j (G.flow t (c s)))
      (abstractActualInitialVariationPhase A G c j t).1 0 :=
    (abstractActualInitialVariationHasDerivAt A G c hc j t hJ).fst
  have hD1 : (abstractActualInitialVariationPhase A G c j t).1=(fderiv ℝ H z u).1 :=
    hOutputD.unique hDer
  change abstractStatePosition A i x=z.1 at hPos
  change abstractStateVelocity A i x=r⁻¹ • z.2 at hVel
  change (∑ k,dY (abstractAtlasEnergy A j) (abstractStatePosition A j y)
      (abstractStateVelocity A j y) k*(abstractActualInitialVariationPhase A G c j t).1 k)=
    ∑ k,dY (abstractAtlasEnergy A i) (abstractStatePosition A i x)
      (abstractStateVelocity A i x) k*(abstractActualInitialVariationPhase A G c i 0).1 k at hConserve
  rw [hPos,hD0,hD1] at hConserve
  have hV : z.2=r • abstractStateVelocity A i x := by
    rw [hVel,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have hY : (H z).1=abstractStatePosition A j y := rfl
  have hYV : (H z).2=r • abstractStateVelocity A j y := rfl
  have hSlipI := abstractUnitStateSlit A i x (by rwa [G.initial,hc0] at hI)
  have hSlipJ := abstractUnitStateSlit A j y hj.1
  rw [actualChartHilbertCLMRead,actualChartHilbertCLMRead]
  unfold actualChartHilbert
  change (∑ k,dY (abstractAtlasEnergy A i) z.1 z.2 k*u.1 k)=
    ∑ k,dY (abstractAtlasEnergy A j) (H z).1 (H z).2 k*(fderiv ℝ H z u).1 k
  rw [hY,hYV]
  have h1 : (∑ k,dY (abstractAtlasEnergy A i) z.1 z.2 k*u.1 k)=
      r*∑ k,dY (abstractAtlasEnergy A i) z.1 (abstractStateVelocity A i x) k*u.1 k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    calc
      _ = dY (abstractAtlasEnergy A i) z.1 (r • abstractStateVelocity A i x) k*u.1 k := by rw [←hV]
      _ = _ := by
        rw [abstractAtlasDYScale A i z.1 (abstractStateVelocity A i x) hz.1 hSlipI.2 r hr k]
        ring
  have h2 : (∑ k,dY (abstractAtlasEnergy A j) (abstractStatePosition A j y)
      (r • abstractStateVelocity A j y) k*(fderiv ℝ H z u).1 k)=
      r*∑ k,dY (abstractAtlasEnergy A j) (abstractStatePosition A j y)
        (abstractStateVelocity A j y) k*(fderiv ℝ H z u).1 k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [abstractAtlasDYScale A j _ _ hSlipJ.1 hSlipJ.2 r hr k]
    ring
  rw [h1,h2,hConserve]

end
end HomogeneousRanders
