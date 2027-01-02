import HomogeneousRanders.AbstractActualChartBump
import HomogeneousRanders.ActualSphereActionHaarSeparatingEigenspace

/-! Faithful compact matrix coordinates provide a genuine
smooth nonnegative kernel supported in any prescribed open
identity neighborhood. Its normalized Haar integral is one.
The cutoff also extends a continuous finite-jet parameter to a
global continuous parameter without changing it where the
averaging kernel is nonzero. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology MeasureTheory
open MeasureTheory.Measure (IsOpenPosMeasure)
open scoped ContDiff
universe u
variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
variable {H : Type u} [NormedRing H] [NormedAlgebra ℝ H] [FiniteDimensional ℝ H] [CompleteSpace H]

set_option linter.unusedSectionVars false in
theorem abstractActualMatrixIdentityBall
    (φ : K→* Hˣ) (hφ : Continuous φ) (hFaith : Injective φ)
    (U : Set K) (hU : IsOpen U) (h1 : (1:K)∈U) :
    ∃ r>0,∀ g : K,dist (φ g).val 1≤r→g∈U := by
  let C : Set H := (fun g : K=>(φ g).val) '' Uᶜ
  have hc : IsCompact C := (hU.isClosed_compl.isCompact).image (Units.continuous_val.comp hφ)
  have hNot : (1:H)∉C := by
    rintro ⟨g,hg,h⟩
    have he : g=1 := hFaith (Units.ext (by simpa using h))
    exact hg (he.symm ▸ h1)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hc.isClosed.isOpen_compl.mem_nhds hNot)
  refine ⟨r/2,by positivity,?_⟩
  intro g hg
  by_contra hn
  exact hsub (Metric.mem_ball.mpr (hg.trans_lt (by linarith))) ⟨g,hn,rfl⟩

set_option linter.unusedSectionVars false in
theorem abstractActualNormalizedMatrixHaarKernel
    (μ : Measure K) [IsFiniteMeasure μ] [IsOpenPosMeasure μ]
    (φ : K→* Hˣ) (hφ : Continuous φ) (hFaith : Injective φ)
    (U : Set K) (hU : IsOpen U) (h1 : (1:K)∈U) :
    ∃ κ : H→ℝ,ContDiff ℝ ∞ κ ∧ (∀ x,0≤κ x) ∧
      (∀ g : K,g∉U→κ (φ g).val=0) ∧ (∫ g : K,κ (φ g).val ∂μ)=1 := by
  obtain ⟨r,hr,hsub⟩ := abstractActualMatrixIdentityBall φ hφ hFaith U hU h1
  let b : ContDiffBump (1:H) := ⟨r/2,r,by positivity,by linarith⟩
  let f := fun g : K=>b (φ g).val
  have hf : Continuous f := b.continuous.comp (Units.continuous_val.comp hφ)
  have hf0 : f 1=1 := by
    unfold f
    rw [map_one]
    change b (1:H) = 1
    exact b.one_of_mem_closedBall (Metric.mem_closedBall_self (by change 0 ≤ r/2; positivity))
  have hfne : f 1 ≠ 0 := by rw [hf0]; norm_num
  have hp : 0<∫ g : K,f g ∂μ := hf.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun g=>b.nonneg) hfne
  let κ := fun x : H=>(∫ g : K,f g ∂μ)⁻¹*b x
  refine ⟨κ,contDiff_const.mul b.contDiff,fun x=>mul_nonneg (inv_nonneg.mpr hp.le) (b.nonneg),?_,?_⟩
  · intro g hg
    have hN : (φ g).val∉Metric.ball (1:H) r := fun h=>hg (hsub g (Metric.mem_ball.mp h).le)
    have hdist : r ≤ dist (φ g).val (1:H) := le_of_not_gt (fun h => hN (Metric.mem_ball.mpr h))
    have hb : b (φ g).val=0 := b.zero_of_le_dist hdist
    simp [κ,hb]
  · change (∫ g : K,(∫ k : K,f k ∂μ)⁻¹ * f g ∂μ) = 1
    rw [integral_const_mul,inv_mul_cancel₀ hp.ne']

set_option linter.unusedSectionVars false in
theorem abstractActualJetParameterCutoff
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : K→* Hˣ) (hφ : Continuous φ) (hFaith : Injective φ)
    (θ : K→E) (U : Set K) (hU : IsOpen U) (h1 : (1:K)∈U) (hθ : ContinuousOn θ U) :
    ∃ Θ : K→E,Continuous Θ ∧ ∃ V : Set K,IsOpen V ∧ (1:K)∈V ∧ V⊆U ∧
      ∀ g∈V,Θ g=θ g := by
  obtain ⟨r,hr,hsub⟩ := abstractActualMatrixIdentityBall φ hφ hFaith U hU h1
  let b : ContDiffBump (1:H) := ⟨r/2,r,by positivity,by linarith⟩
  let Θ := fun g : K=>b (φ g).val • θ g
  have hΘ : Continuous Θ := by
    apply continuous_iff_continuousAt.mpr
    intro g
    by_cases hg : g∈U
    · exact (b.continuous.continuousAt.comp ((Units.continuous_val.comp hφ).continuousAt)).smul
        ((hθ g hg).continuousAt (hU.mem_nhds hg))
    · have hnear : ∀ᶠ z in nhds g,(φ z).val∉Metric.closedBall (1:H) r :=
        ((Units.continuous_val.comp hφ).continuousAt).eventually_mem
          (Metric.isClosed_closedBall.isOpen_compl.mem_nhds (fun h=>hg (hsub g (Metric.mem_closedBall.mp h))))
      apply (continuousAt_const : ContinuousAt (fun _ : K => (0:E)) g).congr_of_eventuallyEq
      filter_upwards [hnear] with z hz
      have hdist : r ≤ dist (φ z).val (1:H) := le_of_not_gt (fun h =>
        hz (Metric.ball_subset_closedBall (Metric.mem_ball.mpr h)))
      have hb : b (φ z).val=0 := b.zero_of_le_dist hdist
      simp [Θ,hb]
  let V := (fun g : K=>(φ g).val) ⁻¹' Metric.ball (1:H) (r/2)
  have hV : IsOpen V := Metric.isOpen_ball.preimage (Units.continuous_val.comp hφ)
  have h1V : (1:K) ∈ V := by
    change (φ 1).val ∈ Metric.ball (1:H) (r/2)
    rw [map_one]
    change (1:H) ∈ Metric.ball (1:H) (r/2)
    exact Metric.mem_ball_self (by positivity)
  refine ⟨Θ,hΘ,V,hV,h1V,?_,?_⟩
  · intro g hg
    exact hsub g ((Metric.mem_ball.mp hg).trans (by linarith)).le
  · intro g hg
    have hg' : (φ g).val ∈ Metric.ball (1:H) (r/2) := hg
    have hb : b (φ g).val = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hg')
    unfold Θ
    rw [hb,one_smul]

end
end HomogeneousRanders
