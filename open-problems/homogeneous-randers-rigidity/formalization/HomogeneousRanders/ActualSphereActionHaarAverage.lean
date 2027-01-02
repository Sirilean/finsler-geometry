import HomogeneousRanders.ActualSphereActionSmoothApproximation
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral

/-! Equivariant Haar averaging of a genuine approximation. The
group acts on the source, and its actual continuous linear
representation acts on the target. Left invariance establishes
equivariance; the same average controls the approximation error
uniformly and therefore cannot vanish on the target sphere. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set

variable {G X E:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def actualEquivariantAverage (μ:Measure G) (ρ:G→* (E→L[ℝ] E)) (a:X→E) (x:X):E:=
  ∫ g:G,ρ g (a (g⁻¹ • x)) ∂μ

theorem actualEquivariantAverage_integrandContinuous (ρ:G→* (E→L[ℝ] E))
    (hρ:Continuous ρ) (a:X→E) (ha:Continuous a) (x:X):
    Continuous (fun g:G=>ρ g (a (g⁻¹ • x))):=
  by
  have _0ctx : CompactSpace G := inferInstance
  have _1ctx : T2Space G := inferInstance
  have _2ctx : SecondCountableTopology G := inferInstance
  have _4ctx : BorelSpace G := inferInstance
  have _5ctx : CompleteSpace E := inferInstance
  exact hρ.clm_apply (ha.comp (continuous_inv.smul continuous_const))

theorem actualEquivariantAverage_integrable (μ:Measure G) [IsFiniteMeasure μ]
    (ρ:G→* (E→L[ℝ] E)) (hρ:Continuous ρ) (a:X→E) (ha:Continuous a) (x:X):
    Integrable (fun g:G=>ρ g (a (g⁻¹ • x))) μ:=
  (actualEquivariantAverage_integrandContinuous ρ hρ a ha x).integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _))

theorem actualEquivariantAverage_equivariant (μ:Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
    (ρ:G→* (E→L[ℝ] E)) (hρ:Continuous ρ) (a:X→E) (ha:Continuous a)
    (h:G) (x:X):
    actualEquivariantAverage μ ρ a (h • x)=ρ h (actualEquivariantAverage μ ρ a x):=by
  let k:=fun g:G=>ρ g (a (g⁻¹ • x))
  let j:=fun g:G=>ρ g (a (g⁻¹ • (h • x)))
  have hk:=actualEquivariantAverage_integrable μ ρ hρ a ha x
  have he:∀ g:G,j (h*g)=ρ h (k g):=by
    intro g
    unfold j k
    rw [mul_inv_rev,mul_smul,inv_smul_smul,map_mul,ContinuousLinearMap.mul_apply]
  unfold actualEquivariantAverage
  change (∫ g:G,j g ∂μ)=ρ h (∫ g:G,k g ∂μ)
  rw [←integral_mul_left_eq_self j h]
  simp_rw [he]
  exact (ρ h).integral_comp_comm hk

theorem actualEquivariantAverage_uniformError (μ:Measure G) [IsProbabilityMeasure μ]
    (ρ:G→* (E→L[ℝ] E)) (hρ:Continuous ρ)
    (a f:X→E) (ha:Continuous a)
    (hf:∀ g x,f (g • x)=ρ g (f x))
    (M δ:ℝ) (hM:0≤M) (hδ:0≤δ)
    (hBound:∀ g,‖ρ g‖≤M) (hApprox:∀ x,‖a x-f x‖≤δ) (x:X):
    ‖actualEquivariantAverage μ ρ a x-f x‖≤M*δ:=by
  have _nonneg := mul_nonneg hM hδ
  have hk:=actualEquivariantAverage_integrable μ ρ hρ a ha x
  have hc:Integrable (fun _ :G=>f x) μ:=integrable_const _
  unfold actualEquivariantAverage
  rw [←show (∫ _ :G,f x ∂μ)=f x by simp,←integral_sub hk hc]
  refine le_trans (norm_integral_le_of_norm_le_const (C := M*δ) ?_) (by simp)
  exact Filter.Eventually.of_forall fun g=>by
    have he:ρ g (f (g⁻¹ • x))=f x:=by rw [←hf,smul_inv_smul]
    rw [←he]
    rw [←map_sub]
    calc
      _≤‖ρ g‖*‖a (g⁻¹ • x)-f (g⁻¹ • x)‖:=(ρ g).le_opNorm _
      _≤M*δ:=(mul_le_mul_of_nonneg_left (hApprox _) (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right (hBound g) hδ)

theorem actualEquivariantAverage_bound (ρ:G→* (E→L[ℝ] E)) (hρ:Continuous ρ):
    ∃ M:ℝ,0<M ∧ ∀ g,‖ρ g‖≤M:=by
  have _0ctx : IsTopologicalGroup G := inferInstance
  have _1ctx : T2Space G := inferInstance
  have _2ctx : SecondCountableTopology G := inferInstance
  have _4ctx : BorelSpace G := inferInstance
  have _5ctx : CompleteSpace E := inferInstance
  obtain ⟨R,hR⟩:=(isCompact_range (continuous_norm.comp hρ)).bddAbove
  exact ⟨max R 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun g=>le_trans (hR ⟨g,rfl⟩) (le_max_left _ _)⟩

end
end HomogeneousRanders
