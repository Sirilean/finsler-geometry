import HomogeneousRanders.ActualSphereActionMatrixComplementIsolation

/-! An actual closed finite-dimensional matrix subgroup is,
near the identity, precisely its one-parameter subspace
in analytic exponential-product coordinates. The ambient
inverse-function theorem and complementary isolation prove
the local chart, without assuming Cartan's closed subgroup
theorem. Left translation subsequently supplies all charts. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff

section
variable {A:Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]

def actualMatrixComplementAddition (L M:Submodule ℝ A):L×M→L[ℝ]A:=
  L.subtypeL.coprod M.subtypeL

end

theorem actualMatrixComplementAddition_bijective {A:Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A] (L M:Submodule ℝ A) (h:IsCompl L M):
    Function.Bijective (actualMatrixComplementAddition L M):=by
  constructor
  · intro x y hxy
    have H:x.1.val+x.2.val=y.1.val+y.2.val:=hxy
    have he:x.1.val-y.1.val=y.2.val-x.2.val:=by
      calc
        x.1.val-y.1.val=(x.1.val+x.2.val)-(y.1.val+x.2.val):=by abel
        _=(y.1.val+y.2.val)-(y.1.val+x.2.val):=by rw [H]
        _=y.2.val-x.2.val:=by abel
    have hz:x.1.val-y.1.val=0:=Submodule.disjoint_def.mp h.disjoint _ (L.sub_mem x.1.property y.1.property)
      (by rw [he];exact M.sub_mem y.2.property x.2.property)
    have hx:x.1=y.1:=Subtype.ext (sub_eq_zero.mp hz)
    have hy:x.2=y.2:=Subtype.ext (by rw [←sub_eq_zero,←neg_eq_zero,neg_sub,←he,hz])
    exact Prod.ext hx hy
  · intro a
    have ha:a∈L⊔M:=by rw [h.sup_eq_top];exact Submodule.mem_top
    obtain ⟨x,hx,y,hy,he⟩:=Submodule.mem_sup.mp ha
    exact ⟨(⟨x,hx⟩,⟨y,hy⟩),he⟩

section
variable {A:Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]

def actualMatrixComplementExponential (L M:Submodule ℝ A) (p:L×M):A:=
  NormedSpace.exp ℝ p.1.val*NormedSpace.exp ℝ p.2.val

end

theorem actualMatrixComplementExponential_smooth {A:Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A] (L M:Submodule ℝ A):
    ContDiff ℝ ∞ (actualMatrixComplementExponential L M):=
  (actualMatrixExp_smooth.comp (L.subtypeL.contDiff.comp contDiff_fst)).mul
    (actualMatrixExp_smooth.comp (M.subtypeL.contDiff.comp contDiff_snd))

theorem actualMatrixComplementExponential_derivative {A:Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A] (L M:Submodule ℝ A):
    HasFDerivAt (actualMatrixComplementExponential L M) (actualMatrixComplementAddition L M) 0:=by
  have hL:= (hasFDerivAt_exp_zero (𝕂:=ℝ) (𝔸:=A)).comp (0:L×M)
    (L.subtypeL.hasFDerivAt.comp 0 (ContinuousLinearMap.fst ℝ L M).hasFDerivAt)
  have hM:= (hasFDerivAt_exp_zero (𝕂:=ℝ) (𝔸:=A)).comp (0:L×M)
    (M.subtypeL.hasFDerivAt.comp 0 (ContinuousLinearMap.snd ℝ L M).hasFDerivAt)
  have h:=hL.mul' hM
  convert h using 1
  all_goals first | rfl | (apply ContinuousLinearMap.ext; intro v; simp [actualMatrixComplementAddition,NormedSpace.exp_zero,add_comm])

variable {A:Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]

theorem actualMatrixSubgroup_expProductChart (H:Subgroup Aˣ)
    (hH:IsClosed (actualMatrixSubgroupValues H))
    (M:Submodule ℝ A)
    (hComp:IsCompl (actualMatrixOneParameterSubspace (actualMatrixSubgroupValues H) hH
      (actualMatrixSubgroupValues_one H) (actualMatrixSubgroupValues_mul H)) M):
    let L:=actualMatrixOneParameterSubspace (actualMatrixSubgroupValues H) hH
      (actualMatrixSubgroupValues_one H) (actualMatrixSubgroupValues_mul H)
    ∃ (e:OpenPartialHomeomorph (L×M) A) (U:Set (L×M)),
      (0:L×M)∈U ∧ IsOpen U ∧ U⊆e.source ∧
      (e:L×M→A)=actualMatrixComplementExponential L M ∧
      ContDiffAt ℝ ∞ e.symm 1 ∧
      ∀ p∈U,e p∈actualMatrixSubgroupValues H↔p.2=0:=by
  let L:=actualMatrixOneParameterSubspace (actualMatrixSubgroupValues H) hH
    (actualMatrixSubgroupValues_one H) (actualMatrixSubgroupValues_mul H)
  obtain ⟨ε,hε,hIso⟩:=actualMatrixComplementIsolation hH M hComp.disjoint.symm
  let B: (L×M)≃L[ℝ]A:=(LinearEquiv.ofBijective (actualMatrixComplementAddition L M).toLinearMap
    (actualMatrixComplementAddition_bijective L M hComp)).toContinuousLinearEquiv
  let f:=actualMatrixComplementExponential L M
  have hf:ContDiffAt ℝ ∞ f 0:=(actualMatrixComplementExponential_smooth L M).contDiffAt
  have hd:HasFDerivAt f (B : (L×M) →L[ℝ] A) 0:=actualMatrixComplementExponential_derivative L M
  let e:=hf.toOpenPartialHomeomorph f hd (by simp)
  have he:(e:L×M→A)=f:=hf.toOpenPartialHomeomorph_coe hd (by simp)
  have he0:(0:L×M)∈e.source:=hf.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hInv:ContDiffAt ℝ ∞ e.symm 1:=by
    have H:=hf.to_localInverse hd (by simp)
    have h0 : f 0 = 1 := by simp [f,actualMatrixComplementExponential]
    rw [h0] at H
    exact H
  let U:=e.source∩{p:L×M|‖p.2.val‖<ε}
  have hU:IsOpen U:=e.open_source.inter (isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)) continuous_const)
  have h0:(0:L×M)∈U:=⟨he0,by change ‖((0:M):A)‖ < ε; simpa using hε⟩
  refine ⟨e,U,h0,hU,inter_subset_left,he,hInv,?_⟩
  intro p hp
  have hL:NormedSpace.exp ℝ p.1.val∈actualMatrixSubgroupValues H:=by
    simpa using (p.1.property (1:ℝ))
  have hLInv:=actualMatrixSubgroupValues_expNeg H p.1.val hL
  constructor
  · intro hP
    have hR:NormedSpace.exp ℝ p.2.val∈actualMatrixSubgroupValues H:=by
      have h:=actualMatrixSubgroupValues_mul H _ hLInv _ hP
      rw [he] at h
      change NormedSpace.exp ℝ (-p.1.val)*(NormedSpace.exp ℝ p.1.val*NormedSpace.exp ℝ p.2.val)∈_ at h
      rw [←mul_assoc,←NormedSpace.exp_add_of_commute (Commute.refl p.1.val |>.neg_left),
        neg_add_cancel,NormedSpace.exp_zero,one_mul] at h
      exact h
    exact Subtype.ext (hIso p.2.val p.2.property hp.2 hR)
  · intro hz
    rw [he]
    change NormedSpace.exp ℝ p.1.val*NormedSpace.exp ℝ p.2.val∈_
    rw [hz]
    simpa using hL

end
end HomogeneousRanders
