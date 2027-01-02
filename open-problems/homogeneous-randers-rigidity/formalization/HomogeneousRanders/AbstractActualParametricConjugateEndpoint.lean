import HomogeneousRanders.AbstractActualConjugateEndpointDifferential

/-! Genuine finite-dimensional parametric version of the scalar
conjugate endpoint differential. Both initial and terminal variables
are genuine chart coordinates of the abstract complete flow. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem abstractActualParametricInitialChartSmooth
    (c : E→AbstractManifoldUnitState A) (p : E) (hc : ContinuousAt c p)
    (i j : I) (hi : abstractUnitStateBase A (c p)∈(A.chart i).source)
    (hj : abstractUnitStateBase A (c p)∈(A.chart j).source)
    (hci : ContDiffAt ℝ 1 (abstractStatePhaseCoordinates A i ∘ c) p) :
    ContDiffAt ℝ 1 (abstractStatePhaseCoordinates A j ∘ c) p := by
  let z := abstractStatePhaseCoordinates A i (c p)
  have hqt := (abstractUnitStateSlit A i (c p) hi).1
  have hqj : (A.chart i).symm z.1∈(A.chart j).source := by
    change (A.chart i).symm (A.chart i (abstractUnitStateBase A (c p)))∈_
    rw [(A.chart i).left_inv hi];exact hj
  have hT := abstractTangentPhaseTransitionSmooth A i j z hqt hqj
  have hbase := (abstractUnitStateBaseContinuous A).continuousAt.comp hc
  apply ((hT.of_le (by simp)).comp p hci).congr_of_eventuallyEq
  filter_upwards [hbase.eventually ((A.chart i).open_source.mem_nhds hi),
    hbase.eventually ((A.chart j).open_source.mem_nhds hj)] with x hx hy
  exact abstractStatePhaseTransition A i j (c x) hx hy

theorem abstractActualParametricConjugateEndpoint
    (hn : 2≤n) (hK : AbstractAtlasScalarFlag A)
    (c : E→AbstractManifoldUnitState A) (p : E) (hc : ContinuousAt c p)
    (i : I) (hi : abstractUnitStateBase A (c p)∈(A.chart i).source)
    (hci : ContDiffAt ℝ 1 (abstractStatePhaseCoordinates A i ∘ c) p)
    (hbase : ∀ᶠ x in nhds p,abstractUnitStateBase A (c x)=abstractUnitStateBase A (c p))
    (T : E→ℝ) (hT : ContDiffAt ℝ 1 T p)
    (hConj : AbstractAtlasConjugateAt A (fun r=>G.flow r (c p)) (T p))
    (j : I) (hj : abstractUnitStateBase A (G.flow (T p) (c p))∈(A.chart j).source) :
    let Y := fun x=>abstractStatePosition A j (G.flow (T x) (c x))
    let U := fun x=>abstractStateVelocity A j (G.flow (T x) (c x))
    HasFDerivAt Y (fderiv ℝ Y p) p ∧ DifferentiableAt ℝ U p ∧
    (∀ v : E,fderiv ℝ Y p v=fderiv ℝ T p v • U p) ∧
    ∀ v : E,fderiv ℝ T p v=0→fderiv ℝ U p v=0→
      fderiv ℝ (abstractStateVelocity A i ∘ c) p v=0 := by
  let Y := fun x=>abstractStatePosition A j (G.flow (T x) (c x))
  let U := fun x=>abstractStateVelocity A j (G.flow (T x) (c x))
  obtain ⟨H,hH,hEq⟩ := abstractActualJointTimeChartSmooth A G (T p) (c p) i j hi hj
  have hP : ContDiffAt ℝ 1 (fun x=>(abstractStatePhaseCoordinates A i (c x),T x)) p := hci.prodMk hT
  have hnear := (hc.prodMk hT.continuousAt).eventually hEq
  have hPhase : ContDiffAt ℝ 1 (fun x=>abstractStatePhaseCoordinates A j (G.flow (T x) (c x))) p := by
    apply ((hH.of_le (by simp)).comp p hP).congr_of_eventuallyEq
    filter_upwards [hnear] with x hx
    exact hx.2
  have hY : DifferentiableAt ℝ Y p := (contDiffAt_fst.comp p hPhase).differentiableAt_one
  have hU : DifferentiableAt ℝ U p := (contDiffAt_snd.comp p hPhase).differentiableAt_one
  have hvel : DifferentiableAt ℝ (abstractStateVelocity A i ∘ c) p :=
    (contDiffAt_snd.comp p hci).differentiableAt_one
  have hTd := hT.differentiableAt_one
  have hLine : ∀ v : E,
      let l := fun s : ℝ=>p+s • v
      AbstractSmoothInitialFamily A (c∘l) ∧
      (∀ᶠ s in nhds 0,abstractUnitStateBase A (c (l s))=abstractUnitStateBase A (c (l 0))) := by
    intro v
    let l := fun s : ℝ=>p+s • v
    have hl : ContDiff ℝ ∞ l := by unfold l;fun_prop
    have hl0 : l 0=p := by simp [l]
    have hlC : ContinuousAt l 0 := hl.continuous.continuousAt
    have hc' : ContinuousAt c (l 0) := by rwa [hl0]
    refine ⟨⟨hc'.comp hlC,?_⟩,?_⟩
    · intro k hk
      have hk' : abstractUnitStateBase A (c p)∈(A.chart k).source := by simpa [l] using hk
      have h := abstractActualParametricInitialChartSmooth A c p hc i k hi hk' hci
      have hL : ContDiffAt ℝ 1 l 0 := (hl.of_le (by simp : (1:WithTop ℕ∞)≤∞)).contDiffAt
      rw [←hl0] at h
      exact h.comp 0 hL
    · filter_upwards [hlC.eventually (by rwa [hl0] : {x | abstractUnitStateBase A (c x)=abstractUnitStateBase A (c p)}∈nhds (l 0))] with s hs
      simpa [hl0] using hs
  refine ⟨hY.hasFDerivAt,hU,?_,?_⟩
  · intro v
    let l := fun s : ℝ=>p+s • v
    have hl : HasDerivAt l v 0 := by
      simpa only [one_smul,zero_add] using
        (hasDerivAt_const (0:ℝ) p).add ((hasDerivAt_id (0:ℝ)).smul_const v)
    have hl0 : l 0=p := by simp [l]
    obtain ⟨hcl,hbl⟩ := hLine v
    have hTd' : HasFDerivAt T (fderiv ℝ T p) (l 0) := by rw [hl0];exact hTd.hasFDerivAt
    have htl : DifferentiableAt ℝ (T∘l) 0 := (hTd'.comp_hasDerivAt 0 hl).differentiableAt
    have h := abstractActualConjugateEndpointDifferential A G hn hK (c∘l) hcl hbl (T∘l) htl
      (by simpa [hl0] using hConj) i j (by simpa [hl0,G.initial] using hi) (by simpa [hl0] using hj)
    have hY' : HasFDerivAt Y (fderiv ℝ Y p) (l 0) := by rw [hl0];exact hY.hasFDerivAt
    have he := hY'.comp_hasDerivAt 0 hl
    have ht := hTd'.comp_hasDerivAt 0 hl
    have ht' : deriv (T∘l) 0=fderiv ℝ T p v := ht.deriv
    have he' := h.1
    change HasDerivAt (Y∘l) (deriv (T∘l) 0 • U (l 0)) 0 at he'
    rw [ht',hl0] at he'
    exact he.unique he'
  · intro v hTv hUv
    let l := fun s : ℝ=>p+s • v
    have hl : HasDerivAt l v 0 := by
      simpa only [one_smul,zero_add] using
        (hasDerivAt_const (0:ℝ) p).add ((hasDerivAt_id (0:ℝ)).smul_const v)
    have hl0 : l 0=p := by simp [l]
    obtain ⟨hcl,hbl⟩ := hLine v
    have hTd' : HasFDerivAt T (fderiv ℝ T p) (l 0) := by rw [hl0];exact hTd.hasFDerivAt
    have htl : DifferentiableAt ℝ (T∘l) 0 := (hTd'.comp_hasDerivAt 0 hl).differentiableAt
    have h := abstractActualConjugateEndpointDifferential A G hn hK (c∘l) hcl hbl (T∘l) htl
      (by simpa [hl0] using hConj) i j (by simpa [hl0,G.initial] using hi) (by simpa [hl0] using hj)
    have hU' : HasFDerivAt U (fderiv ℝ U p) (l 0) := by rw [hl0];exact hU.hasFDerivAt
    have hvel' : HasFDerivAt (abstractStateVelocity A i∘c) (fderiv ℝ (abstractStateVelocity A i∘c) p) (l 0) := by
      rw [hl0];exact hvel.hasFDerivAt
    have ht' : deriv (T∘l) 0=fderiv ℝ T p v := (hTd'.comp_hasDerivAt 0 hl).deriv
    have hu' : deriv (U∘l) 0=fderiv ℝ U p v := (hU'.comp_hasDerivAt 0 hl).deriv
    have hv' : deriv ((abstractStateVelocity A i∘c)∘l) 0=fderiv ℝ (abstractStateVelocity A i∘c) p v :=
      (hvel'.comp_hasDerivAt 0 hl).deriv
    have he := h.2.2 (ht'.trans hTv) (hu'.trans hUv)
    exact hv'.symm.trans he

end
end HomogeneousRanders
