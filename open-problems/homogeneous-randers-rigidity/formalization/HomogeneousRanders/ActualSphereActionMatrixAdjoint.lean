import HomogeneousRanders.ActualSphereActionActualLieRecognition
import Mathlib.Algebra.Lie.OfAssociative

/-! The actual exponential direction space of the closed
matrix group is invariant under conjugation and closed under
the associative commutator. The bracket closure is proved
by differentiating the conjugation curve inside the closed
vector subspace, rather than assuming a Lie algebra. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology

section
variable {A:Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]

def actualMatrixAdjoint (g:Aˣ) (x:A):A:=(g:A)*x*(g⁻¹:Aˣ).val

end

theorem actualMatrixAdjoint_preservesDirections {A:Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A] (H:Subgroup Aˣ)
    (hH:IsClosed (actualMatrixSubgroupValues H)) (g:H)
    (x:actualMatrixIdentityDirections H hH):
    actualMatrixAdjoint g.val x.val∈actualMatrixIdentityDirections H hH:=by
  intro t
  have hs:t • actualMatrixAdjoint g.val x.val=actualMatrixAdjoint g.val (t • x.val):=by
    unfold actualMatrixAdjoint
    simp
  rw [hs,actualMatrixAdjoint,NormedSpace.exp_units_conj]
  obtain ⟨u,hu⟩:=x.property t
  exact ⟨g*u*g⁻¹,by simp [hu]⟩

section
variable {A:Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]

def actualMatrixAdjointLinear (H:Subgroup Aˣ)
    (hH:IsClosed (actualMatrixSubgroupValues H)) (g:H):
    actualMatrixIdentityDirections H hH→ₗ[ℝ]actualMatrixIdentityDirections H hH where
  toFun x:=⟨actualMatrixAdjoint g.val x.val,actualMatrixAdjoint_preservesDirections H hH g x⟩
  map_add':=by
    intro x y
    apply Subtype.ext
    simp [actualMatrixAdjoint,mul_add,add_mul]
  map_smul':=by
    intro r x
    apply Subtype.ext
    simp [actualMatrixAdjoint]

end

theorem actualMatrixAdjoint_mul {A:Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A] (g h:Aˣ) (x:A):
    actualMatrixAdjoint (g*h) x=actualMatrixAdjoint g (actualMatrixAdjoint h x):=by
  simp only [actualMatrixAdjoint,Units.val_mul,mul_inv_rev]
  simp [mul_assoc]

theorem actualMatrixAdjoint_one {A:Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A] (x:A):actualMatrixAdjoint (1:Aˣ) x=x:=by
  simp [actualMatrixAdjoint]

section
variable {A:Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]

theorem actualMatrixAdjointLinear_mul (H:Subgroup Aˣ)
    (hH:IsClosed (actualMatrixSubgroupValues H)) (g h:H):
    actualMatrixAdjointLinear H hH (g*h)=
      (actualMatrixAdjointLinear H hH g).comp (actualMatrixAdjointLinear H hH h):=by
  ext x
  exact actualMatrixAdjoint_mul g.val h.val x.val

theorem actualMatrixAdjointLinear_one (H:Subgroup Aˣ)
    (hH:IsClosed (actualMatrixSubgroupValues H)):
    actualMatrixAdjointLinear H hH (1:H)=LinearMap.id:=by
  ext x
  exact actualMatrixAdjoint_one x.val

end

theorem actualMatrixAdjoint_exp_derivative {A:Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A] (x y:A):
    HasDerivAt (fun t:ℝ=>NormedSpace.exp ℝ (t • x)*y*NormedSpace.exp ℝ (t • (-x)))
      (x*y-y*x) 0:=by
  have h1:=actualMatrixExpCurve_derivative x
  have h2:=actualMatrixExpCurve_derivative (-x)
  have h:HasDerivAt (fun t:ℝ=>NormedSpace.exp ℝ (t • x)*y) (x*y) 0:=
    h1.mul_const y
  simpa [zero_smul,NormedSpace.exp_zero,mul_neg,sub_eq_add_neg] using h.mul h2

variable {A:Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]

theorem actualMatrixIdentityDirections_bracket (H:Subgroup Aˣ)
    (hH:IsClosed (actualMatrixSubgroupValues H))
    (x y:actualMatrixIdentityDirections H hH):
    x.val*y.val-y.val*x.val∈actualMatrixIdentityDirections H hH:=by
  let L:=actualMatrixIdentityDirections H hH
  let f:=fun t:ℝ=>NormedSpace.exp ℝ (t • x.val)*y.val*
      NormedSpace.exp ℝ (t • (-x.val))
  have hf:∀ t:ℝ,f t∈L:=by
    intro t
    obtain ⟨g,hg⟩:=x.property t
    have hInv: (g.val⁻¹:Aˣ).val=NormedSpace.exp ℝ (t • (-x.val)):=by
      have he:NormedSpace.exp ℝ (t • x.val)*NormedSpace.exp ℝ (t • (-x.val))=1:=by
        rw [smul_neg,←NormedSpace.exp_add_of_commute ((Commute.refl (t • x.val)).neg_right)]
        simp
      rw [←hg] at he
      calc
        (g.val⁻¹:Aˣ).val=(g.val⁻¹:Aˣ).val*1:=by simp
        _=(g.val⁻¹:Aˣ).val*(g.val.val*NormedSpace.exp ℝ (t • (-x.val))):=by rw [he]
        _=NormedSpace.exp ℝ (t • (-x.val)):=by rw [←mul_assoc,Units.inv_mul,one_mul]
    rw [show f t=actualMatrixAdjoint g.val y.val by simp [f,actualMatrixAdjoint,hg,hInv]]
    exact actualMatrixAdjoint_preservesDirections H hH g y
  have hd:=actualMatrixAdjoint_exp_derivative x.val y.val
  have hs:∀ t:ℝ,slope f 0 t∈L:=by
    intro t
    exact L.smul_mem _ (L.sub_mem (hf t) (hf 0))
  have hc:IsClosed (L:Set A):=L.closed_of_finiteDimensional
  exact hc.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hd) (Eventually.of_forall hs)

def actualMatrixLieSubalgebra (H:Subgroup Aˣ)
    (hH:IsClosed (actualMatrixSubgroupValues H)):LieSubalgebra ℝ A where
  toSubmodule:=actualMatrixIdentityDirections H hH
  lie_mem':=by
    intro x y hx hy
    exact actualMatrixIdentityDirections_bracket H hH ⟨x,hx⟩ ⟨y,hy⟩

end
end HomogeneousRanders
