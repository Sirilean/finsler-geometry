import HomogeneousRanders.ActualKillingContinuousJet
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Smoothing the time variable of a continuous finite jet by a true
smooth compactly supported convolution. Smoothness in spatial and
time variables follows by pushforward of the compact time measure
to the finite-dimensional parameter pair. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff

theorem actualFiniteJetTimeConvolutionSmooth
    {E H V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [SecondCountableTopology V]
    (a b : ℝ) (θ : ℝ→H) (hθ : Continuous θ)
    (Ψ : E×H→V) (hΨ : ContDiff ℝ ∞ Ψ)
    (ρ : ℝ→ℝ) (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (fun p : ℝ×E=>∫ r in Icc a b,ρ (r-p.1) • Ψ (p.2,θ r)) := by
  let G := Icc a b
  letI : CompactSpace G := isCompact_iff_compactSpace.mp isCompact_Icc
  let μ := Measure.comap (Subtype.val : G→ℝ) volume
  letI : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [(MeasurableEmbedding.subtype_coe (measurableSet_Icc : MeasurableSet (Icc a b))).comap_apply volume univ]
    simp
    exact (isCompact_Icc (a:=a) (b:=b)).measure_lt_top⟩
  let Θ : G→ℝ×H := fun r=>(r.val,θ r.val)
  have hΘ : Continuous Θ := continuous_subtype_val.prodMk (hθ.comp continuous_subtype_val)
  let f : (ℝ×E)×(ℝ×H)→V := fun p=>ρ (p.2.1-p.1.1) • Ψ (p.1.2,p.2.2)
  have hf : ContDiff ℝ ∞ f := by
    apply (hρ.comp ((contDiff_fst.comp contDiff_snd).sub (contDiff_fst.comp contDiff_fst))).smul
    exact hΨ.comp ((contDiff_snd.comp contDiff_fst).prodMk (contDiff_snd.comp contDiff_snd))
  have h := actualSmoothPushforwardIntegral μ Θ hΘ f hf
  have he : (fun p : ℝ×E=>∫ r : G,f (p,Θ r) ∂μ)=
      (fun p : ℝ×E=>∫ r in Icc a b,ρ (r-p.1) • Ψ (p.2,θ r)) := by
    funext p
    exact integral_subtype_comap (μ:=volume) (s:=Icc a b) measurableSet_Icc (fun r => ρ (r-p.1) • Ψ (p.2,θ r))
  rwa [he] at h

end
end HomogeneousRanders
