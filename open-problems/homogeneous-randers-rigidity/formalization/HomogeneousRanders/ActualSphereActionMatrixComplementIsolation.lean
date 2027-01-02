import HomogeneousRanders.ActualSphereActionMatrixNormalizedLimits

/-! The genuine matrix subgroup has no small exponential
in a complementary subspace except zero. Otherwise normalized
small logs in the finite-dimensional unit sphere have a
convergent subsequence; the preceding integer-power limit
places its nonzero limit in both complementary summands.
This is the crucial closed-subgroup local isolation proof. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff

section
variable {A:Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def actualMatrixSubgroupValues (H:Subgroup Aˣ):Set A:=Set.range (fun u:H=>(u.val:A))

end

theorem actualMatrixSubgroupValues_one {A:Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] (H:Subgroup Aˣ):(1:A)∈actualMatrixSubgroupValues H:=⟨1,rfl⟩

theorem actualMatrixSubgroupValues_mul {A:Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] (H:Subgroup Aˣ):
    ∀ a∈actualMatrixSubgroupValues H,∀ b∈actualMatrixSubgroupValues H,a*b∈actualMatrixSubgroupValues H:=by
  rintro a ⟨u,rfl⟩ b ⟨v,rfl⟩
  exact ⟨u*v,rfl⟩

variable {A:Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem actualMatrixSubgroupValues_expNeg (H:Subgroup Aˣ) (z:A)
    (hz:NormedSpace.exp ℝ z∈actualMatrixSubgroupValues H):
    NormedSpace.exp ℝ (-z)∈actualMatrixSubgroupValues H:=by
  obtain ⟨u,hu⟩:=hz
  have hh:NormedSpace.exp ℝ z*NormedSpace.exp ℝ (-z)=1:=by
    rw [←NormedSpace.exp_add_of_commute (Commute.refl z |>.neg_right),add_neg_cancel,NormedSpace.exp_zero]
  have he:(u.val⁻¹:Aˣ).val=NormedSpace.exp ℝ (-z):=by
    calc
      _=(u.val⁻¹:Aˣ).val*1:=by rw [mul_one]
      _=(u.val⁻¹:Aˣ).val*(NormedSpace.exp ℝ z*NormedSpace.exp ℝ (-z)):=by rw [hh]
      _=NormedSpace.exp ℝ (-z):=by rw [←mul_assoc,←hu,Units.inv_mul,one_mul]
  exact ⟨u⁻¹,he⟩

theorem actualMatrixComplementIsolation {H:Subgroup Aˣ}
    (hH:IsClosed (actualMatrixSubgroupValues H)) [FiniteDimensional ℝ A]
    (M:Submodule ℝ A)
    (hDisj:Disjoint M (actualMatrixOneParameterSubspace (actualMatrixSubgroupValues H) hH
      (actualMatrixSubgroupValues_one H) (actualMatrixSubgroupValues_mul H))):
    ∃ ε:ℝ,0<ε ∧ ∀ z∈M,‖z‖<ε→
      NormedSpace.exp ℝ z∈actualMatrixSubgroupValues H→z=0:=by
  by_contra h
  push_neg at h
  have hSeq:∀ n:ℕ,∃ z:A,z∈M ∧ ‖z‖<((n:ℝ)+1)⁻¹ ∧
      NormedSpace.exp ℝ z∈actualMatrixSubgroupValues H ∧ z≠0:=by
    intro n
    exact h _ (by positivity)
  choose z hzM hzSmall hzExp hzNZ using hSeq
  have hRlim:Tendsto (fun n:ℕ=>((n:ℝ)+1)⁻¹) atTop (nhds 0):=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hzNorm:Tendsto (fun n=>‖z n‖) atTop (nhds 0):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRlim
      (fun n=>norm_nonneg _) (fun n=>(hzSmall n).le)
  have hzLim:Tendsto z atTop (nhds 0):=tendsto_zero_iff_norm_tendsto_zero.mpr hzNorm
  let w:=fun n=>‖z n‖⁻¹ • z n
  have hwNorm:∀ n,‖w n‖=1:=by
    intro n
    unfold w
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hzNZ n))]
  have hwM:∀ n,w n∈M:=fun n=>M.smul_mem _ (hzM n)
  have hwSphere:∀ n,w n∈sphere (0:A) 1:=fun n=>by simpa [mem_sphere,dist_zero_right] using hwNorm n
  obtain ⟨v,hv,φ,hφ,hvLim⟩:=(isCompact_sphere (0:A) 1).isSeqCompact hwSphere
  have hvM:v∈M:=M.closed_of_finiteDimensional.mem_of_tendsto hvLim
    (Eventually.of_forall fun n=>hwM (φ n))
  have hvL:v∈actualMatrixOneParameterDirections (actualMatrixSubgroupValues H):=
    actualMatrixNormalizedLimit_oneParameter (actualMatrixSubgroupValues H) hH
      (actualMatrixSubgroupValues_one H) (actualMatrixSubgroupValues_mul H) (z ∘ φ)
      (fun n=>hzNZ (φ n)) (hzLim.comp hφ.tendsto_atTop)
      (fun n=>hzExp (φ n)) (fun n=>actualMatrixSubgroupValues_expNeg H _ (hzExp (φ n))) v hvLim
  have hv0:v=0:=Submodule.disjoint_def.mp hDisj v hvM hvL
  rw [hv0,mem_sphere,dist_self] at hv
  norm_num at hv

end
end HomogeneousRanders
