import HomogeneousRanders.AbstractActualScalarUniversalSphere
import HomogeneousRanders.AbstractActualScalarIsometryInvariant

/-! A genuinely lifted complete geodesic flow keeps the exact
projection equality. The pulled-back atlas has the original
scalar flag equation chart by chart, and its actual scalar
coefficient is identical to that downstairs. The common scalar
angle ODE therefore detects precisely the same conjugate times. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v w
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
  {E : Type w} [TopologicalSpace E] [T2Space E] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I) (p : E→M) (hLocal : IsLocalHomeomorph p)
local notation "B" => abstractPullbackFinslerAtlas A p hLocal

theorem abstractPullbackAtlasScalarFlag (hK : AbstractAtlasScalarFlag A) :
    AbstractAtlasScalarFlag B := by
  intro j q v hq hv
  exact hK j.i q v (abstractCoverAtlasChartTarget A p j q hq) hv

theorem abstractActualCoverFlowWithProjection (hp : IsCoveringMap p)
    (G : AbstractActualCompleteFlow (AbstractAtlasGeo A)) :
    ∃ F : AbstractActualCompleteFlow (AbstractAtlasGeo B),
      ∀ t z,abstractCoverUnitDown A p hLocal (F.flow t z)=
        G.flow t (abstractCoverUnitDown A p hLocal z) := by
  let H := abstractCoverUnitFibreProductHomeomorph A p hLocal
  let P := abstractPullbackStateProjection p (abstractUnitStateBase A)
  let hP := abstractPullbackStateCovering p (abstractUnitStateBase A) hp (abstractUnitStateBaseContinuous A)
  let hcont := abstractAtlasCompleteFlowContinuous A G
  let L := abstractCompleteCoverFlow hP G hcont
  let F := fun t z=>H.symm (L t (H z))
  have hOver : ∀ t z,abstractCoverUnitDown A p hLocal (F t z)=
      G.flow t (abstractCoverUnitDown A p hLocal z) := by
    intro t z
    have he : abstractCoverUnitDown A p hLocal (F t z)=P (L t (H z)) := by
      change (abstractCoverUnitFibreProduct A p hLocal (H.symm (L t (H z)))).val.2=(L t (H z)).val.2
      exact congrArg Prod.snd (congrArg Subtype.val (H.apply_symm_apply _))
    rw [he]
    exact abstractCompleteCoverFlowOver hP G hcont t (H z)
  refine ⟨⟨F,?_,?_,G.radius,G.positive,?_⟩,hOver⟩
  · intro z
    change H.symm (L 0 (H z))=z
    exact (congrArg H.symm (abstractCompleteCoverFlowInitial hP G hcont (H z))).trans
      (H.symm_apply_apply z)
  · intro s t z
    change H.symm (L (s+t) (H z))=H.symm (L s (H (H.symm (L t (H z)))))
    rw [H.apply_symm_apply]
    exact congrArg H.symm (abstractCompleteCoverFlowAdd hP G hcont s t (H z))
  · intro t z r hr
    let c := fun r=>F (t+r) z
    have hc : Continuous c :=
      H.symm.continuous.comp ((abstractCompleteCoverFlowContinuous hP G hcont (H z)).comp
        (continuous_const.add continuous_id))
    have hd : AbstractAtlasGeo A G.radius (abstractCoverUnitDown A p hLocal∘c) := by
      have he : (abstractCoverUnitDown A p hLocal∘c)=
          (fun r=>G.flow (t+r) (abstractCoverUnitDown A p hLocal z)) :=
        funext (fun r=>hOver (t+r) z)
      rw [he]
      exact G.actualAtEveryTime t _
    exact abstractCoverAtlasGeoAt A p hLocal c r hc.continuousAt (hd r hr)

variable (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
  (F : AbstractActualCompleteFlow (AbstractAtlasGeo (abstractPullbackFinslerAtlas A p hLocal)))
  (hOver : ∀ (t : ℝ) (z : AbstractManifoldUnitState (abstractPullbackFinslerAtlas A p hLocal)),abstractCoverUnitDown A p hLocal (F.flow t z)=
    G.flow t (abstractCoverUnitDown A p hLocal z))

include G F in
theorem abstractActualCoverScalarState (hn : 2≤n) (hK : AbstractAtlasScalarFlag A)
    (z : AbstractManifoldUnitState B) :
    abstractActualStateScalar B z=abstractActualStateScalar A (abstractCoverUnitDown A p hLocal z) := by
  obtain ⟨j,hj⟩ := (B).cover (abstractUnitStateBase B z)
  have hi : abstractUnitStateBase A (abstractCoverUnitDown A p hLocal z)∈(A.chart j.i).source := by
    change abstractTangentBase A (abstractCoverTangentDown A p hLocal z.val) ∈ (A.chart j.i).source
    rw [abstractCoverTangentDownBase,congrFun j.over (abstractTangentBase B z.val)]
    exact hj.2
  rw [abstractActualStateScalarRegistration B F hn (abstractPullbackAtlasScalarFlag A p hLocal hK) z j hj,
    abstractActualStateScalarRegistration A G hn hK (abstractCoverUnitDown A p hLocal z) j.i hi,
    (abstractCoverUnitCoordinates A p hLocal j z hj).1,(abstractCoverUnitCoordinates A p hLocal j z hj).2]
  rfl

include hOver in
theorem abstractActualCoverScalarConjugateIff (hn : 2≤n) (hK : AbstractAtlasScalarFlag A)
    (z : AbstractManifoldUnitState B) (T : ℝ) :
    AbstractAtlasConjugateAt B (fun r=>F.flow r z) T↔
      AbstractAtlasConjugateAt A (fun r=>G.flow r (abstractCoverUnitDown A p hLocal z)) T := by
  let z₀ := abstractCoverUnitDown A p hLocal z
  let κ := fun t=>abstractActualStateScalar A (G.flow t z₀)
  have he : (fun t=>abstractActualStateScalar B (F.flow t z))=κ := by
    funext t
    rw [abstractActualCoverScalarState A p hLocal G F hn hK (F.flow t z),hOver]
  have hκ := (abstractActualScalarAlongFlowSmooth A G hn hK z₀).continuous
  obtain ⟨θ,hθ0,hθ⟩ := scalarJacobiAngleGlobal κ hκ 0
  have hθ' : ∀ t,HasDerivAt θ (scalarJacobiAngleField
      (fun r=>abstractActualStateScalar B (F.flow r z)) t (θ t)) t := by
    rw [he];exact hθ
  rw [abstractActualScalarAngleConjugateIff B F hn (abstractPullbackAtlasScalarFlag A p hLocal hK) z θ hθ0 hθ' T,
    abstractActualScalarAngleConjugateIff A G hn hK z₀ θ hθ0 hθ T]

include hOver in
theorem abstractActualCoverScalarFirstConjugateIff (hn : 2≤n) (hK : AbstractAtlasScalarFlag A)
    (z : AbstractManifoldUnitState B) (T : ℝ) :
    AbstractAtlasFirstConjugateAt B (fun r=>F.flow r z) T↔
      AbstractAtlasFirstConjugateAt A (fun r=>G.flow r (abstractCoverUnitDown A p hLocal z)) T := by
  unfold AbstractAtlasFirstConjugateAt
  simp only [abstractActualCoverScalarConjugateIff A p hLocal G F hOver hn hK z]

end
end HomogeneousRanders
