import HomogeneousRanders.ActualSphereActionPositiveCompactSpectrum
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Average the genuine rank-one operators associated with
a continuous orbit in a real Hilbert representation of a
compact group. The integral is taken first in the closed
submodule of compact operators, guaranteeing compactness.
This avoids assuming a Peter--Weyl decomposition. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def actualRankOne (v:E):E→L[ℝ]E:=(innerSL ℝ v).smulRight v

theorem actualRankOne_apply [CompleteSpace E] (v x:E):actualRankOne v x=inner ℝ v x • v:=by
  rfl

theorem actualRankOne_continuous [CompleteSpace E]:Continuous (actualRankOne (E:=E)):=by
  unfold actualRankOne
  exact ((ContinuousLinearMap.smulRightL ℝ E E).continuous.comp (innerSL ℝ).continuous).clm_apply continuous_id

-- The original completeness instance remains in the same position.
variable [CompleteSpace E]

theorem actualRankOne_compact (v:E):IsCompactOperator (actualRankOne v):=by
  rw [isCompactOperator_iff_exists_mem_nhds_image_subset_compact]
  let K:=(fun r:ℝ=>r • v) '' Metric.closedBall 0 ‖v‖
  refine ⟨Metric.closedBall 0 1,Metric.closedBall_mem_nhds _ (by norm_num),K,
    (isCompact_closedBall _ _).image (continuous_id.smul continuous_const),?_⟩
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨inner ℝ v x,?_,(actualRankOne_apply v x).symm⟩
  have hx1:‖x‖≤1:=by simpa [Metric.mem_closedBall,dist_zero_right] using hx
  have H:=abs_real_inner_le_norm v x
  have h:=H.trans (by nlinarith [norm_nonneg v])
  simpa [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using h

section
variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

def actualHaarCovariance (μ:Measure G)
    (ρ:G→* (E≃ₗᵢ[ℝ]E)) (v:E):E→L[ℝ]E:=
  ∫ g:G,actualRankOne (ρ g v) ∂μ

end

theorem actualHaarCovariance_integrable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ:Measure G) [IsFiniteMeasure μ]
    (ρ:G→* (E≃ₗᵢ[ℝ]E)) (hρ:∀ v:E,Continuous fun g:G=>ρ g v) (v:E):
    Integrable (fun g:G=>actualRankOne (ρ g v)) μ:=by
  exact (actualRankOne_continuous.comp (hρ v)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem actualHaarCovariance_compact {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ:Measure G) [IsFiniteMeasure μ]
    (ρ:G→* (E≃ₗᵢ[ℝ]E)) (hρ:∀ v:E,Continuous fun g:G=>ρ g v) (v:E):
    IsCompactOperator (actualHaarCovariance μ ρ v):=by
  let K:=compactOperator (RingHom.id ℝ) E E
  have hK:IsClosed (K:Set (E→L[ℝ]E)):=isClosed_setOf_isCompactOperator
  letI:CompleteSpace K:=hK.completeSpace_coe
  let f:=fun g:G=>(⟨actualRankOne (ρ g v),actualRankOne_compact (ρ g v)⟩:K)
  have hf:Continuous f:=(actualRankOne_continuous.comp (hρ v)).subtype_mk _
  have hI:Integrable f μ:=hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let I:K→L[ℝ](E→L[ℝ]E):=K.subtypeL
  have h:=(I.integral_comp_comm hI).symm
  change ((∫ g:G,f g ∂μ):K).val=actualHaarCovariance μ ρ v at h
  rw [←h]
  exact (∫ g:G,f g ∂μ).property

variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

theorem actualHaarCovariance_apply (μ:Measure G) [IsFiniteMeasure μ]
    (ρ:G→* (E≃ₗᵢ[ℝ]E)) (hρ:∀ v:E,Continuous fun g:G=>ρ g v) (v x:E):
    actualHaarCovariance μ ρ v x=∫ g:G,inner ℝ (ρ g v) x • ρ g v ∂μ:=by
  let I: (E→L[ℝ]E)→L[ℝ]E:=ContinuousLinearMap.apply ℝ E x
  have h:=I.integral_comp_comm (actualHaarCovariance_integrable μ ρ hρ v)
  simpa [actualHaarCovariance,actualRankOne_apply,I] using h.symm

theorem actualHaarCovariance_inner (μ:Measure G) [IsFiniteMeasure μ]
    (ρ:G→* (E≃ₗᵢ[ℝ]E)) (hρ:∀ v:E,Continuous fun g:G=>ρ g v) (v x y:E):
    inner ℝ (actualHaarCovariance μ ρ v x) y=
      ∫ g:G,inner ℝ (ρ g v) x*inner ℝ (ρ g v) y ∂μ:=by
  rw [actualHaarCovariance_apply μ ρ hρ]
  have hf:Continuous (fun g:G=>inner ℝ (ρ g v) x • ρ g v):=
    ((hρ v).inner continuous_const).smul (hρ v)
  have hI:=hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (μ:=μ)
  have h:inner ℝ y (∫ g:G,inner ℝ (ρ g v) x • ρ g v ∂μ)=
      ∫ g:G,inner ℝ y (inner ℝ (ρ g v) x • ρ g v) ∂μ:=((innerSL ℝ y).integral_comp_comm hI).symm
  rw [real_inner_comm]
  rw [h]
  apply integral_congr_ae
  exact Eventually.of_forall fun g=>by dsimp only; rw [real_inner_smul_right,real_inner_comm y]

theorem actualHaarCovariance_symmetric (μ:Measure G) [IsFiniteMeasure μ]
    (ρ:G→* (E≃ₗᵢ[ℝ]E)) (hρ:∀ v:E,Continuous fun g:G=>ρ g v) (v:E):
    (actualHaarCovariance μ ρ v).toLinearMap.IsSymmetric:=by
  intro x y
  change inner ℝ (actualHaarCovariance μ ρ v x) y = inner ℝ x (actualHaarCovariance μ ρ v y)
  rw [actualHaarCovariance_inner μ ρ hρ,real_inner_comm (actualHaarCovariance μ ρ v y) x,actualHaarCovariance_inner μ ρ hρ]
  apply integral_congr_ae
  exact Eventually.of_forall fun g=>mul_comm _ _

theorem actualHaarCovariance_positive (μ:Measure G) [IsFiniteMeasure μ]
    (ρ:G→* (E≃ₗᵢ[ℝ]E)) (hρ:∀ v:E,Continuous fun g:G=>ρ g v) (v x:E):
    0≤actualPositiveQuadratic (actualHaarCovariance μ ρ v) x:=by
  unfold actualPositiveQuadratic
  rw [actualHaarCovariance_inner μ ρ hρ]
  exact integral_nonneg fun g=>mul_self_nonneg _

theorem actualHaarCovariance_commutes (μ:Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
    (ρ:G→* (E≃ₗᵢ[ℝ]E)) (hρ:∀ v:E,Continuous fun g:G=>ρ g v) (v x:E) (a:G):
    actualHaarCovariance μ ρ v (ρ a x)=ρ a (actualHaarCovariance μ ρ v x):=by
  rw [actualHaarCovariance_apply μ ρ hρ,actualHaarCovariance_apply μ ρ hρ]
  let k:=fun g:G=>inner ℝ (ρ g v) (ρ a x) • ρ g v
  have hkI:Integrable (fun g:G=>inner ℝ (ρ g v) x • ρ g v) μ:=
    (((hρ v).inner continuous_const).smul (hρ v)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hC:ρ a (∫ g:G,inner ℝ (ρ g v) x • ρ g v ∂μ)=
      ∫ g:G,ρ a (inner ℝ (ρ g v) x • ρ g v) ∂μ:=
    ((ρ a).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hkI).symm
  rw [hC]
  have hTrans:∫ g:G,k g ∂μ=∫ g:G,k (a*g) ∂μ:=(integral_mul_left_eq_self k a).symm
  rw [show (fun g:G=>inner ℝ (ρ g v) (ρ a x) • ρ g v)=k from rfl,hTrans]
  apply integral_congr_ae
  exact Eventually.of_forall fun g=>by
    dsimp only
    unfold k
    rw [map_mul]
    change inner ℝ (ρ a (ρ g v)) (ρ a x) • ρ a (ρ g v)=_
    rw [(ρ a).inner_map_map,map_smul]

end
end HomogeneousRanders
