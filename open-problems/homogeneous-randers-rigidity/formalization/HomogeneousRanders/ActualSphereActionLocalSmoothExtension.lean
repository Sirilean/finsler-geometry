import HomogeneousRanders.ActualSphereActionSmoothParametricAverage

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff

theorem actualOpenSmoothRepresentative
    {E V:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f:E→V) (x:E) (hf:∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ f z):
    ∃ g:E→V,ContDiff ℝ ∞ g ∧ g=ᶠ[nhds x] f:=by
  obtain ⟨U,hsubU,hU,hUx⟩:=mem_nhds_iff.mp hf
  have hfU : ContDiffOn ℝ ∞ f U := fun z hz => (show ContDiffAt ℝ ∞ f z from hsubU hz).contDiffWithinAt
  obtain ⟨r,hr,hrU⟩:=Metric.mem_nhds_iff.mp (hU.mem_nhds hUx)
  let b:ContDiffBump x:=⟨r/3,2*r/3,by positivity,by linarith⟩
  have hsub:Metric.closedBall x b.rOut ⊆ U:=by
    intro y hy
    apply hrU
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (by change 2*r/3<r;linarith))
  refine ⟨fun y=>b y • f y,smoothBumpLocalizedProduct x b f U hU hsub hfU,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds x (show 0<b.rIn from b.rIn_pos)] with y hy
  rw [b.one_of_mem_closedBall hy,one_smul]

theorem actualOpenSmoothRepresentativePair
    {E V W:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f:E→V) (g:E→W) (x:E) (hf:∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ f z) (hg:∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ g z):
    ∃ F:E→V,∃ G:E→W,ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧
        ∀ᶠ y in nhds x,F y=f y ∧ G y=g y:=by
  obtain ⟨F,hF,heF⟩:=actualOpenSmoothRepresentative f x hf
  obtain ⟨G,hG,heG⟩:=actualOpenSmoothRepresentative g x hg
  exact ⟨F,G,hF,hG,heF.and heG⟩

theorem actualInverseSmoothNear
    {E V:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (q:E→V) (v:E) (B:E ≃L[ℝ] V)
    (hq:ContDiffAt ℝ ∞ q v) (hd:HasFDerivAt q (B:E →L[ℝ] V) v)
    (hs:∀ᶠ z in 𝓝 v, ContDiffAt ℝ ∞ q z) :
    ∀ᶠ w in 𝓝 (q v), ContDiffAt ℝ ∞ (hq.localInverse hd (by simp)) w := by
  let e := hq.toOpenPartialHomeomorph q hd (by simp)
  have ht : q v ∈ e.target := hq.image_mem_toOpenPartialHomeomorph_target hd (by simp)
  have he : e.symm (q v) = v := hq.localInverse_apply_image hd (by simp)
  have htend : Tendsto e.symm (𝓝 (q v)) (𝓝 v) := by
    have h : Tendsto e.symm (𝓝 (q v)) (𝓝 (e.symm (q v))) := e.symm.continuousAt ht
    rwa [he] at h
  have ho : IsOpen (Set.range (fun D : E ≃L[ℝ] V => (D : E →L[ℝ] V))) := ContinuousLinearEquiv.isOpen
  have hc : ContinuousAt (fderiv ℝ q) v := (show ContDiffAt ℝ ∞ (fderiv ℝ q) v from hq.fderiv_right (by simp)).continuousAt
  have hi := hc.eventually (ho.mem_nhds (show fderiv ℝ q v ∈ _ from ⟨B,hd.fderiv.symm⟩))
  filter_upwards [e.open_target.mem_nhds ht, htend.eventually hs, htend.eventually hi] with w hw hwq hwD
  obtain ⟨D,hD⟩ := hwD
  have hdw : HasFDerivAt q (D:E →L[ℝ] V) (e.symm w) := by
    rw [hD]
    exact (hwq.differentiableAt (by simp)).hasFDerivAt
  exact e.contDiffAt_symm hw hdw hwq

end
end HomogeneousRanders
