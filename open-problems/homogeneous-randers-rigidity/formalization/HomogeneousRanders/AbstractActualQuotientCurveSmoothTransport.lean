import HomogeneousRanders.AbstractActualQuotientCurveLocalTransport

/-! Genuine local piecewise C¹ equivalence through the universal
cover. The downward implication uses the ambient inverse of an
actual pulled chart. The upward implication uses its genuine
sphere parametrization. The expressions agree only locally in
a covering sheet, which is enough for ContDiffWithinAt. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v w
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
  {E : Type w} [TopologicalSpace E] [T2Space E] [SimplyConnectedSpace E] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I) (p : E→M) (hp : IsCoveringMap p)
local notation "hLocal" => abstractCoveringLocalHomeomorph hp
local notation "B" => abstractPullbackFinslerAtlas A p hLocal
variable (D : AbstractRoundAtlasDiffeomorphism (abstractPullbackFinslerAtlas A p (abstractCoveringLocalHomeomorph hp)))

theorem abstractActualQuotientCurveSmoothWithinIff
    (γ : ℝ→RoundSphereType n) (c : ℝ→M) (U : Set ℝ) (t : ℝ) (ht : t∈U)
    (hγ : ContinuousWithinAt γ U t)
    (hOver : ∀ᶠ r in nhdsWithin t U,c r=p (D.base.symm (γ r)))
    (hOver0 : c t=p (D.base.symm (γ t)))
    (i : I) (hi : c t∈(A.chart i).source) :
    ContDiffWithinAt ℝ 1 (fun r=>(γ r).val) U t↔
      ContDiffWithinAt ℝ 1 (fun r=>A.chart i (c r)) U t := by
  have hi' : p (D.base.symm (γ t))∈(A.chart i).source := by rwa [←hOver0]
  obtain ⟨j,s,hs,q,rfl,hq,hX,hY⟩ :=
    abstractActualQuotientLocalPulledChart A p hp D (γ t) i hi'
  let C := abstractRoundPulledSphereChart B D j s hs
  change C.X q=(γ t).val at hX
  have hYq : C.Y (γ t).val=q := by rw [←hX,C.leftInverse q hq]
  have hYs : ContDiffAt ℝ ∞ C.Y (γ t).val :=
    C.smoothY.contDiffAt (C.YdomainOpen.mem_nhds (C.imageInYdomain ⟨q,hq,hX⟩))
  have hXc : ContDiffAt ℝ ∞ C.X q := C.smoothX.contDiffAt (C.openU.mem_nhds hq)
  have hYnear : (fun r=>C.Y (γ r).val)=ᶠ[nhdsWithin t U](fun r=>A.chart j.i (c r)) := by
    filter_upwards [hγ.eventually hY,hOver] with r hr ho
    exact hr.trans (congrArg (A.chart j.i) ho).symm
  have hY0 : C.Y (γ t).val=A.chart j.i (c t) := hYnear.eq_of_nhdsWithin ht
  have hImage : ∀ᶠ r in nhdsWithin t U,(γ r).val∈C.X '' C.U := by
    obtain ⟨O,hO,hEq⟩ := C.relativelyOpen
    have hO0 : (γ t).val∈O := by
      have h : (γ t).val∈C.X '' C.U := ⟨q,hq,hX⟩
      rw [hEq] at h
      exact h.1
    filter_upwards [(continuous_subtype_val.continuousAt.comp_continuousWithinAt hγ).eventually
      (hO.mem_nhds hO0)] with r hr
    rw [hEq]
    exact ⟨hr,(γ r).property⟩
  constructor
  · intro h
    have h' : ContDiffWithinAt ℝ 1 (fun r=>C.Y (γ r).val) U t :=
      (hYs.of_le (by simp : (1:WithTop ℕ∞)≤∞)).comp_contDiffWithinAt t h
    exact h'.congr_of_eventuallyEq hYnear.symm hY0.symm
  · intro h
    have he : A.chart j.i (c t)=q := hY0.symm.trans hYq
    have hX' : ContDiffAt ℝ 1 C.X (A.chart j.i (c t)) := by rw [he];exact hXc.of_le (by simp)
    have h' : ContDiffWithinAt ℝ 1 (fun r=>C.X (A.chart j.i (c r))) U t :=
      hX'.comp_contDiffWithinAt t h
    have hNear : (fun r=>C.X (A.chart j.i (c r)))=ᶠ[nhdsWithin t U](fun r=>(γ r).val) := by
      filter_upwards [hImage,hYnear] with r hr he
      rw [←he,C.rightInverse _ hr]
    have h0 : C.X (A.chart j.i (c t))=(γ t).val := by rw [he,hX]
    exact h'.congr_of_eventuallyEq hNear.symm h0.symm

end
end HomogeneousRanders
