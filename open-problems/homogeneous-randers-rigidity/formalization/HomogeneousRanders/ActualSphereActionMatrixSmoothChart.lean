import HomogeneousRanders.ActualSphereActionMatrixIdentityChart
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Shrink the actual matrix subgroup exponential-product
chart so its ambient inverse is smooth at every point in
the open chart. The set of invertible derivatives is open
(v4.24), and the true smooth inverse theorem applies pointwise.
Consequently all translated subgroup charts have actual smooth
transition, multiplication and inversion expressions. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff

section
variable {A:Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]

theorem actualMatrixSubgroup_expProductChart_regular (H:Subgroup Aˣ)
    (hH:IsClosed (actualMatrixSubgroupValues H))
    (M:Submodule ℝ A)
    (hComp:IsCompl (actualMatrixIdentityDirections H hH) M):
    let L:=actualMatrixIdentityDirections H hH
    ∃ (e:OpenPartialHomeomorph (L×M) A) (U:Set (L×M)),
      (0:L×M)∈U ∧ IsOpen U ∧ U⊆e.source ∧
      (e:L×M→A)=actualMatrixComplementExponential L M ∧
      (∀ p∈U,ContDiffAt ℝ ∞ e.symm (e p)) ∧
      ∀ p∈U,e p∈actualMatrixSubgroupValues H↔p.2=0:=by
  let L:=actualMatrixIdentityDirections H hH
  obtain ⟨e,U,h0,hU,hUsub,he,hInv,hSlice⟩:=actualMatrixSubgroup_expProductChart H hH M hComp
  let f:=actualMatrixComplementExponential L M
  let D:=fun p:L×M=>fderiv ℝ f p
  let K:=Set.range ((↑):((L×M)≃L[ℝ]A)→((L×M)→L[ℝ]A))
  have hD:Continuous D:=(actualMatrixComplementExponential_smooth L M).continuous_fderiv (by simp)
  have hK:IsOpen K:=ContinuousLinearEquiv.isOpen
  let B: (L×M)≃L[ℝ]A:=(LinearEquiv.ofBijective (actualMatrixComplementAddition L M).toLinearMap
    (actualMatrixComplementAddition_bijective L M hComp)).toContinuousLinearEquiv
  have h0D:D 0∈K:=⟨B,(actualMatrixComplementExponential_derivative L M).fderiv.symm⟩
  let V:=U∩D ⁻¹' K
  have hV:IsOpen V:=hU.inter (hK.preimage hD)
  refine ⟨e,V,⟨h0,h0D⟩,hV,fun p hp=>hUsub hp.1,he,?_,fun p hp=>hSlice p hp.1⟩
  intro p hp
  obtain ⟨C,hC⟩:=hp.2
  have heSrc:p∈e.source:=hUsub hp.1
  have heT:e p∈e.target:=e.map_source heSrc
  have heInv:e.symm (e p)=p:=e.left_inv heSrc
  have hDer:HasFDerivAt (e:L×M→A) (C : (L×M) →L[ℝ] A) (e.symm (e p)):=by
    rw [heInv,he,hC]
    exact ((actualMatrixComplementExponential_smooth L M).differentiable (by simp) p).hasFDerivAt
  exact e.contDiffAt_symm heT hDer (by rw [heInv,he];exact (actualMatrixComplementExponential_smooth L M).contDiffAt)

end

theorem actualMatrixSubgroup_chartTransition_smooth {A:Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A] {L M:Submodule ℝ A}
    (e:OpenPartialHomeomorph (L×M) A)
    (hForward:(e:L×M→A)=actualMatrixComplementExponential L M)
    (U:Set (L×M)) (hInv:∀ p∈U,ContDiffAt ℝ ∞ e.symm (e p))
    (a b:Aˣ) (x:L) (p:L×M) (hp:p∈U)
    (hxy:e p=(b⁻¹:Aˣ).val * (a.val * NormedSpace.exp ℝ x.val)):
    ContDiffAt ℝ ∞ (fun l:L=>(e.symm ((b⁻¹:Aˣ).val*(a.val*NormedSpace.exp ℝ l.val))).1) x:=by
  have hF:ContDiffAt ℝ ∞ (fun l:L=>(b⁻¹:Aˣ).val*(a.val*NormedSpace.exp ℝ l.val)) x:=
    contDiffAt_const.mul (contDiffAt_const.mul (actualMatrixExp_smooth.contDiffAt.comp x L.subtypeL.contDiff.contDiffAt))
  have hE:=hInv p hp
  rw [congrFun hForward p, (congrFun hForward p).symm.trans hxy] at hE
  exact contDiff_fst.contDiffAt.comp x (hE.comp x hF)

theorem actualMatrixSubgroup_chartMultiplication_smooth {A:Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A] {L M:Submodule ℝ A}
    (e:OpenPartialHomeomorph (L×M) A)
    (U:Set (L×M)) (hInv:∀ p∈U,ContDiffAt ℝ ∞ e.symm (e p))
    (a b c:Aˣ) (x y:L) (p:L×M) (hp:p∈U)
    (hxy:e p=(c⁻¹:Aˣ).val*((a.val*NormedSpace.exp ℝ x.val)*(b.val*NormedSpace.exp ℝ y.val))):
    ContDiffAt ℝ ∞ (fun z:L×L=>(e.symm ((c⁻¹:Aˣ).val*
      ((a.val*NormedSpace.exp ℝ z.1.val)*(b.val*NormedSpace.exp ℝ z.2.val)))).1) (x,y):=by
  have hF:ContDiff ℝ ∞ (fun z:L×L=>(c⁻¹:Aˣ).val*
      ((a.val*NormedSpace.exp ℝ z.1.val)*(b.val*NormedSpace.exp ℝ z.2.val))):=
    contDiff_const.mul ((contDiff_const.mul (actualMatrixExp_smooth.comp (L.subtypeL.contDiff.comp contDiff_fst))).mul
      (contDiff_const.mul (actualMatrixExp_smooth.comp (L.subtypeL.contDiff.comp contDiff_snd))))
  have hE:=hInv p hp
  rw [hxy] at hE
  exact contDiff_fst.contDiffAt.comp (x,y) (hE.comp (x,y) hF.contDiffAt)

theorem actualMatrixSubgroup_chartInversion_smooth {A:Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A] {L M:Submodule ℝ A}
    (e:OpenPartialHomeomorph (L×M) A)
    (U:Set (L×M)) (hInv:∀ p∈U,ContDiffAt ℝ ∞ e.symm (e p))
    (a b:Aˣ) (x:L) (p:L×M) (hp:p∈U)
    (hxy:e p=(b⁻¹:Aˣ).val*(NormedSpace.exp ℝ (-x.val)*(a⁻¹:Aˣ).val)):
    ContDiffAt ℝ ∞ (fun z:L=>(e.symm ((b⁻¹:Aˣ).val*
      (NormedSpace.exp ℝ (-z.val)*(a⁻¹:Aˣ).val))).1) x:=by
  have hF:ContDiff ℝ ∞ (fun z:L=>(b⁻¹:Aˣ).val*(NormedSpace.exp ℝ (-z.val)*(a⁻¹:Aˣ).val)):=
    contDiff_const.mul ((actualMatrixExp_smooth.comp L.subtypeL.contDiff.neg).mul contDiff_const)
  have hE:=hInv p hp
  rw [hxy] at hE
  exact contDiff_fst.contDiffAt.comp x (hE.comp x hF.contDiffAt)

end
end HomogeneousRanders
