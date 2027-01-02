import HomogeneousRanders.ActualSphereActionActualMatrixEmbedding

/-! The actual exponential-product chart restricts to a
homeomorphism between a genuine open subset of the
one-parameter vector space and a relative open neighborhood
of the identity in the closed matrix subgroup. Inverse and
forward chart formulas are explicit ambient smooth germs. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff

variable {A:Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]

def actualMatrixIdentityDirections (H:Subgroup Aˣ)
    (hH:IsClosed (actualMatrixSubgroupValues H)):Submodule ℝ A:=
  actualMatrixOneParameterSubspace (actualMatrixSubgroupValues H) hH
    (actualMatrixSubgroupValues_one H) (actualMatrixSubgroupValues_mul H)

theorem actualMatrixIdentityChart (H:Subgroup Aˣ)
    (hH:IsClosed (actualMatrixSubgroupValues H)):
    let L:=actualMatrixIdentityDirections H hH
    ∃ (V:Set L) (W:Set (actualMatrixSubgroupValues H)),
      IsOpen V ∧ (0:L)∈V ∧ IsOpen W ∧
      (⟨1,actualMatrixSubgroupValues_one H⟩:actualMatrixSubgroupValues H)∈W ∧
      ∃ e:V≃ₜW,∀ z:V,(e z).val.val=NormedSpace.exp ℝ z.val.val:=by
  let L:=actualMatrixIdentityDirections H hH
  obtain ⟨M,hM⟩:=Submodule.exists_isCompl L
  obtain ⟨E,U,h0,hU,hUsub,hE,hInv,hSlice⟩:=actualMatrixSubgroup_expProductChart H hH M hM
  let V:Set L:={l|(l,0)∈U}
  let W:Set (actualMatrixSubgroupValues H):={h|h.val∈E '' U}
  have hVo:IsOpen V:=hU.preimage (continuous_id.prodMk continuous_const)
  have hV0:(0:L)∈V:=h0
  have hEU:IsOpen (E '' U):=E.isOpen_image_of_subset_source hU hUsub
  have hWo:IsOpen W:=hEU.preimage continuous_subtype_val
  have hE0:E 0=(1:A):=by rw [hE];simp [actualMatrixComplementExponential,NormedSpace.exp_zero]
  have hW1:(⟨1,actualMatrixSubgroupValues_one H⟩:actualMatrixSubgroupValues H)∈W:=⟨0,h0,hE0⟩
  let f:V→W:=fun l=>⟨⟨E (l.val,0),(hSlice _ l.property).mpr rfl⟩,⟨(l.val,0),l.property,rfl⟩⟩
  let g:W→V:=fun h=>⟨(E.symm h.val.val).1,by
    obtain ⟨p,hp,he⟩:=h.property
    have hh:E.symm h.val.val=p:=by rw [←he,E.left_inv (hUsub hp)]
    have hp0:p.2=0:=(hSlice p hp).mp (by rw [he];exact h.val.property)
    rw [hh]
    change (p.1, (0:M)) ∈ U
    rw [←hp0]
    exact hp⟩
  have hfv:∀ l:V,g (f l)=l:=by
    intro l
    apply Subtype.ext
    change (E.symm (E (l.val,0))).1=l.val
    rw [E.left_inv (hUsub l.property)]
  have hgf:∀ h:W,f (g h)=h:=by
    intro h
    obtain ⟨p,hp,he⟩:=h.property
    have hh:E.symm h.val.val=p:=by rw [←he,E.left_inv (hUsub hp)]
    have hp0:p.2=0:=(hSlice p hp).mp (by rw [he];exact h.val.property)
    apply Subtype.ext
    apply Subtype.ext
    change E ((E.symm h.val.val).1,0)=h.val.val
    rw [hh,←hp0]
    exact he
  have hf:Continuous f:=by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have he:(fun l:V=>E (l.val,0))=fun l:V=>NormedSpace.exp ℝ l.val.val:=by
      funext l
      rw [hE]
      simp [actualMatrixComplementExponential,NormedSpace.exp_zero]
    rw [he]
    exact NormedSpace.exp_continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hg:Continuous g:=by
    apply Continuous.subtype_mk
    apply Continuous.comp continuous_fst
    let j:W→E.target:=fun h=>⟨h.val.val,by
      obtain ⟨p,hp,he⟩:=h.property
      rw [←he]
      exact E.map_source (hUsub hp)⟩
    have hj:Continuous j:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact (continuousOn_iff_continuous_restrict.mp E.symm.continuousOn).comp hj
  refine ⟨V,W,hVo,hV0,hWo,hW1,⟨⟨f,g,hfv,hgf⟩,hf,hg⟩,?_⟩
  intro z
  change E (z.val,0)=_
  rw [hE]
  simp [actualMatrixComplementExponential,NormedSpace.exp_zero]

end
end HomogeneousRanders
