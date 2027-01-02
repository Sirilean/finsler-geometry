import HomogeneousRanders.ActualSphereActionRealSU2LadderGap
import HomogeneousRanders.ActualSphereActionInvariantFormDerivative

/-! Real elementary minimum Rayleigh quotient for a positive
bilinear form and an injective linear map. Compactness is of
the ordinary norm unit sphere; homogeneity transfers the
minimum to every nonzero vector. No complex spectral theorem
or classification of Lie algebra representations is assumed. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped BigOperators

section
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem actualBilinearContinuous (B:V→ₗ[ℝ]V→ₗ[ℝ]ℝ):
    Continuous (fun p:V×V=>B p.1 p.2):=by
  let b:=Module.finBasis ℝ V
  have he:(fun p:V×V=>B p.1 p.2)=fun p=>∑ i,∑ j,
      b.repr p.1 i*b.repr p.2 j*B (b i) (b j):=by
    funext p
    exact actualFiniteBilinear_basisExpansion B p.1 p.2
  rw [he]
  apply continuous_finset_sum
  intro i hi
  apply continuous_finset_sum
  intro j hj
  exact (((b.coord i).toContinuousLinearMap.continuous.comp continuous_fst).mul
    ((b.coord j).toContinuousLinearMap.continuous.comp continuous_snd)).mul continuous_const

end

theorem actualPositiveBilinear_nonneg {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (B:V→ₗ[ℝ]V→ₗ[ℝ]ℝ)
    (hPos:∀ v≠0,0<B v v) (v:V):0≤B v v:=by
  by_cases h:v=0
  · simp [h]
  · exact (hPos v h).le

variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem actualSkewRayleigh_minimum (B:V→ₗ[ℝ]V→ₗ[ℝ]ℝ)
    (hPos:∀ v≠0,0<B v v) (A:V→ₗ[ℝ]V) (hA:Function.Injective A)
    (hNonzero:∃ v:V,v≠0):
    ∃ m:ℝ,0<m∧∃ u:V,u≠0∧B (A u) (A u)=m*B u u∧
      ∀ v:V,m*B v v≤B (A v) (A v):=by
  let K:=Metric.sphere (0:V) 1
  have hK:IsCompact K:=isCompact_sphere _ _
  letI:CompactSpace K:=isCompact_iff_compactSpace.mp hK
  obtain ⟨v,hv⟩:=hNonzero
  have hNorm:0<‖v‖:=norm_pos_iff.mpr hv
  have hKnonempty:Nonempty K:=⟨⟨‖v‖⁻¹ • v,by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hNorm),inv_mul_cancel₀ hNorm.ne']⟩⟩
  have hk0:∀ u:K,u.val≠0:=by
    intro u hu
    have h:u.val∈Metric.sphere (0:V) 1:=u.property
    rw [Metric.mem_sphere,hu,dist_self] at h
    norm_num at h
  have hA0:∀ u:K,A u.val≠0:=fun u he=>hk0 u (hA (by simpa using he))
  let f:=fun u:K=>B (A u.val) (A u.val)/B u.val u.val
  have hAc:Continuous (fun u:K=>A u.val):=A.toContinuousLinearMap.continuous.comp continuous_subtype_val
  have hBc:=actualBilinearContinuous B
  have hf:Continuous f:=(hBc.comp (hAc.prodMk hAc)).div
    (hBc.comp (continuous_subtype_val.prodMk continuous_subtype_val))
    (fun u=>(hPos u.val (hk0 u)).ne')
  obtain ⟨u,hu,hmin⟩:=(isCompact_univ:IsCompact (univ:Set K)).exists_isMinOn
    Set.univ_nonempty hf.continuousOn
  let m:=f u
  have hm:0<m:=div_pos (hPos _ (hA0 u)) (hPos _ (hk0 u))
  have he:B (A u.val) (A u.val)=m*B u.val u.val:=by
    unfold m f
    field_simp [(hPos _ (hk0 u)).ne']
  refine ⟨m,hm,u.val,hk0 u,he,?_⟩
  intro w
  by_cases hw:w=0
  · simp [hw]
  · have hn:0<‖w‖:=norm_pos_iff.mpr hw
    let z:K:=⟨‖w‖⁻¹ • w,by
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']⟩
    have hle:m≤f z:=hmin (mem_univ z)
    have hr:f z=B (A w) (A w)/B w w:=by
      unfold f z
      simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
      field_simp [hn.ne',(hPos w hw).ne']
    rw [hr] at hle
    exact (le_div_iff₀ (hPos w hw)).mp hle

theorem actualQuadratic_linear_zero (a b:ℝ)
    (h:∀ t:ℝ,0≤2*t*a+t^2*b):a=0:=by
  have hb:0≤b:=by linarith [h 1,h (-1)]
  rcases eq_or_lt_of_le hb with hb0|hbP
  · subst b
    linarith [h 1,h (-1)]
  · have hT:=h (-a/b)
    have he:2*(-a/b)*a+(-a/b)^2*b=-(a^2)/b:=by
      field_simp [hbP.ne']
      ring
    rw [he] at hT
    have hh:=mul_nonneg hT hbP.le
    rw [div_mul_cancel₀ _ hbP.ne'] at hh
    nlinarith

end
end HomogeneousRanders
