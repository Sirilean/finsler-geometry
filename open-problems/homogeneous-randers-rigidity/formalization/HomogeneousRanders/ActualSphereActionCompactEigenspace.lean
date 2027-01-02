import HomogeneousRanders.ActualSphereActionHaarCovariance
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A nonzero eigenspace of a genuine compact operator is
finite dimensional: its restriction is a nonzero multiple of
the identity, so the closed unit ball is compact. This is
independent of any compact spectral decomposition. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def actualCompactEigenSubspace (T:E→L[ℝ]E) («λ»:ℝ):Submodule ℝ E:=
  LinearMap.ker (T-«λ» • ContinuousLinearMap.id ℝ E).toLinearMap

theorem actualCompactEigenSubspace_mem [CompleteSpace E] (T:E→L[ℝ]E) («λ»:ℝ) (x:E):
    x∈actualCompactEigenSubspace T «λ»↔T x=«λ» • x:=by
  unfold actualCompactEigenSubspace
  change T x-«λ» • x=0 ↔ _
  exact sub_eq_zero

theorem actualCompactEigenSubspace_closed [CompleteSpace E] (T:E→L[ℝ]E) («λ»:ℝ):
    IsClosed (actualCompactEigenSubspace T «λ»:Set E):=by
    have h : (actualCompactEigenSubspace T «λ»:Set E) = {x | T x = «λ» • x} := Set.ext (actualCompactEigenSubspace_mem T «λ»)
    rw [h]
    exact isClosed_eq T.continuous (continuous_const.smul continuous_id)

variable [CompleteSpace E]

theorem actualCompactEigenSubspace_finite (T:E→L[ℝ]E) (hT:IsCompactOperator T)
    («λ»:ℝ) («hλ»:«λ»≠0):
    FiniteDimensional ℝ (actualCompactEigenSubspace T «λ»):=by
  let V:=actualCompactEigenSubspace T «λ»
  have hV:IsClosed (V:Set E):=actualCompactEigenSubspace_closed T «λ»
  letI:CompleteSpace V:=hV.completeSpace_coe
  have hTV:∀ x∈V,T x∈V:=by
    intro x hx
    have h: T x=«λ» • x:=(actualCompactEigenSubspace_mem T «λ» x).mp hx
    rw [h]
    exact V.smul_mem «λ» hx
  let R:=T.toLinearMap.restrict hTV
  have hTL : IsCompactOperator T.toLinearMap := hT
  have hR:IsCompactOperator R:=hTL.restrict hTV hV
  have he:«λ»⁻¹ • R=LinearMap.id:=by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change «λ»⁻¹ • T x.val=x.val
    rw [(actualCompactEigenSubspace_mem T «λ» x.val).mp x.property,smul_smul,inv_mul_cancel₀ «hλ»,one_smul]
  have hI:IsCompactOperator (LinearMap.id:V→ₗ[ℝ]V):=by
    rw [←he]
    exact hR.smul «λ»⁻¹
  have hBall:=hI.isCompact_closure_image_closedBall 1
  have hK:IsCompact (Metric.closedBall (0:V) 1):=by
    simpa [LinearMap.id_coe,Set.image_id,Metric.isClosed_closedBall.closure_eq] using hBall
  exact FiniteDimensional.of_isCompact_closedBall₀ ℝ zero_lt_one hK

theorem actualCompactEigenSubspace_invariant {G:Type*} [Group G]
    (ρ:G→*(E≃ₗᵢ[ℝ]E)) (T:E→L[ℝ]E)
    (hComm:∀ g x,T (ρ g x)=ρ g (T x))
    («λ»:ℝ) (g:G) (x:E) (hx:x∈actualCompactEigenSubspace T «λ»):
    ρ g x∈actualCompactEigenSubspace T «λ»:=by
  apply (actualCompactEigenSubspace_mem T «λ» _).mpr
  rw [hComm,(actualCompactEigenSubspace_mem T «λ» x).mp hx,map_smul]

def actualCompactEigenRepresentation {G:Type*} [Group G]
    (ρ:G→*(E≃ₗᵢ[ℝ]E)) (T:E→L[ℝ]E)
    (hComm:∀ g x,T (ρ g x)=ρ g (T x)) («λ»:ℝ):
    G→*(actualCompactEigenSubspace T «λ»≃ₗᵢ[ℝ]actualCompactEigenSubspace T «λ») where
  toFun g:=
    {toLinearEquiv:=
      {toFun:=fun v=>⟨ρ g v.val,actualCompactEigenSubspace_invariant ρ T hComm «λ» g v.val v.property⟩
       invFun:=fun v=>⟨ρ g⁻¹ v.val,actualCompactEigenSubspace_invariant ρ T hComm «λ» g⁻¹ v.val v.property⟩
       left_inv:=by intro v;apply Subtype.ext;change ρ g⁻¹ (ρ g v.val) = v.val;rw [map_inv];exact (ρ g).symm_apply_apply v.val
       right_inv:=by intro v;apply Subtype.ext;change ρ g (ρ g⁻¹ v.val) = v.val;rw [map_inv];exact (ρ g).apply_symm_apply v.val
       map_add':=by intro u v;apply Subtype.ext;exact map_add _ _ _
       map_smul':=by intro a v;apply Subtype.ext;exact map_smul _ _ _}
     norm_map':=fun v=>(ρ g).norm_map v.val}
  map_one':=by ext v;exact congrArg (fun a : E ≃ₗᵢ[ℝ] E => a v.val) (map_one ρ)
  map_mul':=by intro g h;ext v;exact congrArg (fun a : E ≃ₗᵢ[ℝ] E => a v.val) (map_mul ρ g h)

end
end HomogeneousRanders
