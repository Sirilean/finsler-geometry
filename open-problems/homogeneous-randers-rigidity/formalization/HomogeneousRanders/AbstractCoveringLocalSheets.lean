import HomogeneousRanders.AbstractCoverAtlasStateIdentification

/-! An evenly covered neighbourhood gives a genuine local chart
of a topological covering. This derives the local-homeomorphism
input of the pulled-back smooth Finsler atlas from the covering
itself using the discrete fibre in the actual full sheet homeomorphism. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
  {p : E→X}

theorem abstractCoveringLocalHomeomorph (hp : IsCoveringMap p) :
    IsLocalHomeomorph p := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  let C := coverChart hp (p x)
  let P := p ⁻¹' C.U
  let x' : P := ⟨x,C.memU⟩
  let k := (C.homeo x').2
  letI : DiscreteTopology (CoverFiber p (p x)) := (hp (p x)).1
  let S : Set P := {z | (C.homeo z).2=k}
  have hS : IsOpen S := (isOpen_discrete ({k} : Set (CoverFiber p (p x)))).preimage (continuous_snd.comp C.homeo.continuous)
  let U : Set E := Subtype.val '' S
  have hU : IsOpen U := C.openPreimage.isOpenMap_subtype_val S hS
  have hx : x∈U := ⟨x',rfl,rfl⟩
  have hUP : U⊆P := by rintro y ⟨z,hz,rfl⟩;exact z.property
  let f : U→C.U := fun y=>⟨p y.val,hUP y.property⟩
  let b : C.U→E := fun w=>(C.homeo.symm (w,k)).val
  have hbproj : ∀ w : C.U,p (b w)=w.val := by
    intro w
    rw [←C.proj_eq (C.homeo.symm (w,k)),C.homeo.apply_symm_apply]
  have hbU : ∀ w : C.U,b w∈U := by
    intro w
    refine ⟨C.homeo.symm (w,k),?_,rfl⟩
    change (C.homeo (C.homeo.symm (w,k))).2=k
    rw [C.homeo.apply_symm_apply]
  let g : C.U→U := fun w=>⟨b w,hbU w⟩
  have hfc : Continuous f := (hp.continuous.comp continuous_subtype_val).subtype_mk _
  have hgc : Continuous g :=
    (continuous_subtype_val.comp (C.homeo.symm.continuous.comp
      (continuous_id.prodMk continuous_const))).subtype_mk _
  let H : U≃ₜ C.U :=
    { toFun:=f,invFun:=g,
      left_inv:=fun u=>by
        obtain ⟨z,hz,he⟩ := u.property
        apply Subtype.ext
        change (C.homeo.symm (f u,k)).val=u.val
        have hh : C.homeo z=(f u,k) := by
          apply Prod.ext
          · apply Subtype.ext
            rw [C.proj_eq]
            exact congrArg p he
          · exact hz
        rw [←hh,C.homeo.symm_apply_apply,he]
      right_inv:=fun w=>Subtype.ext (hbproj w)
      continuous_toFun:=hfc,continuous_invFun:=hgc }
  have he : U.restrict p=(Subtype.val : C.U→X)∘H := rfl
  refine ⟨U,hU.mem_nhds hx,?_⟩
  rw [he]
  exact C.openU.isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding

end
end HomogeneousRanders
