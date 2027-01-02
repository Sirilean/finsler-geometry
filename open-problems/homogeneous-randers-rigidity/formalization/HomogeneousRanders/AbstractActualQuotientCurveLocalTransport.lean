import HomogeneousRanders.AbstractActualHomogeneousScalarQuotientCorollaries

/-! Local speed comparison with the original arbitrary Finsler
atlas. A genuine sphere curve over a downstairs curve is read in
an actual covering sheet and a pulled chart. Its physical norm
equals the original chart norm on the differentiated curve.
This is valid at every differentiable interior time, with no
global coordinate choice or reversible-metric assumption. -/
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
local notation "F" => abstractActualRoundSphereMetric B D
local notation "V" => Vec (Fin (n+1))

set_option linter.unusedSectionVars false in
theorem abstractActualQuotientLocalPulledChart
    (x : RoundSphereType n) (i : I) (hi : p (D.base.symm x)∈(A.chart i).source) :
    ∃ j : AbstractCoverAtlasIndex A p,∃ s : ℝ,∃ hs : s*s=1,∃ q : Vec (Fin n),
      j.i=i ∧ q∈abstractRoundPulledDomain B D j s ∧
      abstractRoundPulledX B D j s q=x.val ∧
      (∀ᶠ z : RoundSphereType n in nhds x,
        abstractRoundPulledY B D j s hs z.val=A.chart i (p (D.base.symm z))) := by
  obtain ⟨sheet,hx,hSheet⟩ := hLocal (D.base.symm x)
  let j : AbstractCoverAtlasIndex A p := ⟨i,sheet,hSheet⟩
  have hj : D.base.symm x∈((B).chart j).source := by
    refine ⟨hx,?_⟩
    change sheet (D.base.symm x)∈(A.chart i).source
    rw [←hSheet]
    exact hi
  obtain ⟨s,hs,hxs⟩ := actualStereoTwoCover x
  let q := (B).chart j (D.base.symm x)
  have hq : q∈abstractRoundPulledDomain B D j s := by
    refine ⟨((B).chart j).map_source hj,?_⟩
    change (D.base (((B).chart j).symm ((B).chart j (D.base.symm x)))).val∈_
    rw [((B).chart j).left_inv hj,D.base.apply_symm_apply]
    exact hxs
  have hX : abstractRoundPulledX B D j s q=x.val := by
    rw [abstractRoundPulledXFormula B D j s hs q hq]
    change (D.base (((B).chart j).symm ((B).chart j (D.base.symm x)))).val=x.val
    rw [((B).chart j).left_inv hj,D.base.apply_symm_apply]
  refine ⟨j,s,hs,q,rfl,hq,hX,?_⟩
  have hNear : ∀ᶠ z : RoundSphereType n in nhds x,z.val∈actualStereoDomain s :=
    continuous_subtype_val.continuousAt.eventually ((actualStereoDomainOpen s).mem_nhds hxs)
  filter_upwards [hNear] with z hz
  have h : actualStereoPointMap s hs (actualStereoY s z.val)=z :=
    Subtype.ext (actualStereoRightInverse s hs z.val z.property hz)
  change abstractRoundAtlasCoordinate B D.base.symm s hs j (actualStereoY s z.val)=_
  change ((B).chart j) (D.base.symm (actualStereoPointMap s hs (actualStereoY s z.val)))=_
  rw [h]
  exact abstractCoverAtlasChartForward A p j (D.base.symm z)

theorem abstractActualQuotientCurveSpeedLocal
    (γ : ℝ→RoundSphereType n) (c : ℝ→M) (t : ℝ)
    (hγ : ContinuousAt γ t)
    (hDer : DifferentiableAt ℝ (fun r=>(γ r).val) t)
    (hOver : ∀ᶠ r in nhds t,c r=p (D.base.symm (γ r)))
    (i : I) (hi : c t∈(A.chart i).source) :
    (F).F (γ t).val (deriv (fun r=>(γ r).val) t)=
      A.norm i (A.chart i (c t)) (deriv (fun r=>A.chart i (c r)) t) := by
  have hi' : p (D.base.symm (γ t))∈(A.chart i).source := by
    rwa [←hOver.self_of_nhds]
  obtain ⟨j,s,hs,q,rfl,hq,hX,hY⟩ := abstractActualQuotientLocalPulledChart A p hp D (γ t) i hi'
  let C := abstractRoundPulledSphereChart B D j s hs
  change C.X q=(γ t).val at hX
  let v := deriv (fun r=>(γ r).val) t
  have hTan : Tangent (γ t).val v := by
    have h := dotCurveDerivativeActual (fun r=>(γ r).val) (fun r=>(γ r).val) t _ _ hDer.hasDerivAt hDer.hasDerivAt
    have he : (fun r=>dot (γ r).val (γ r).val)=fun _=>1 := funext (fun r=>(γ r).property)
    rw [he] at h
    have h0 := h.unique (hasDerivAt_const t (1:ℝ))
    rw [dotComm v (γ t).val] at h0
    change dot (γ t).val v=0
    linarith
  obtain ⟨w,hw,_⟩ := C.tangentBijective q hq v (by rw [hX];exact hTan)
  have hYq : C.Y (γ t).val=q := by rw [←hX,C.leftInverse q hq]
  have hYs : ContDiffAt ℝ ∞ C.Y (γ t).val := C.smoothY.contDiffAt
    (C.YdomainOpen.mem_nhds (C.imageInYdomain ⟨q,hq,hX⟩))
  have hYD : HasDerivAt (fun r=>C.Y (γ r).val) (fderiv ℝ C.Y (γ t).val v) t :=
    ((hYs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hDer.hasDerivAt)
  have hYv : fderiv ℝ C.Y (γ t).val v=w := by
    rw [←hX,←hw,chartDifferentialLeftInverse C q w hq]
  have he : (fun r=>C.Y (γ r).val)=ᶠ[nhds t](fun r=>A.chart j.i (c r)) := by
    filter_upwards [hγ.eventually hY,hOver] with r hr ho
    exact hr.trans (congrArg (A.chart j.i) ho).symm
  have hq' : A.chart j.i (c t)=q := he.eq_of_nhds.symm.trans hYq
  have hwd : deriv (fun r=>A.chart j.i (c r)) t=w := by
    rw [←he.deriv_eq,hYD.deriv,hYv]
  change (F).F (γ t).val v=A.norm j.i (A.chart j.i (c t)) (deriv (fun r=>A.chart j.i (c r)) t)
  rw [hq',hwd,←hX,←hw]
  exact abstractRoundPulledGauge B D j s hs q w hq

end
end HomogeneousRanders
