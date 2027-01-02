import HomogeneousRanders.ActualUniversalCoverLifts
import HomogeneousRanders.AbstractHomogeneousCompleteFlow

/-! Pulling a genuine topological covering back along the state-bundle
base map produces a genuine covering of the state space. For a
smooth local isometric covering of manifolds this fibre product
is exactly the upstairs tangent state bundle: a downstairs tangent
vector has a unique lift at its selected upstairs base point. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Topology
variable {E X S : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace S]
  (p : E→X) (base : S→X)

abbrev AbstractCoverPullbackState := {z : E×S // p z.1=base z.2}

def abstractPullbackStateProjection : AbstractCoverPullbackState p base→S :=
  fun z=>z.val.2

def abstractPullbackStateBase : AbstractCoverPullbackState p base→E :=
  fun z=>z.val.1

omit [TopologicalSpace X] in
theorem abstractPullbackStateProjectionContinuous [TopologicalSpace X] :
    Continuous (abstractPullbackStateProjection p base) :=
  continuous_snd.comp continuous_subtype_val

omit [TopologicalSpace X] in
theorem abstractPullbackStateBaseContinuous [TopologicalSpace X] :
    Continuous (abstractPullbackStateBase p base) :=
  continuous_fst.comp continuous_subtype_val

noncomputable def abstractPullbackStateFiberHomeo (s : S) :
    CoverFiber (abstractPullbackStateProjection p base) s ≃ₜ CoverFiber p (base s) := by
  let f := fun z : CoverFiber (abstractPullbackStateProjection p base) s =>
    (⟨z.val.val.1,by
      change p z.val.val.1 = base s
      exact z.val.property.trans (congrArg base (mem_singleton_iff.mp z.property))⟩ :
      CoverFiber p (base s))
  let g := fun e : CoverFiber p (base s) =>
    (⟨⟨(e.val,s),mem_singleton_iff.mp e.property⟩,mem_singleton_iff.mpr rfl⟩ :
      CoverFiber (abstractPullbackStateProjection p base) s)
  exact
    { toFun:=f,invFun:=g,
      left_inv:=fun z=>by
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · exact (mem_singleton_iff.mp z.property).symm
      right_inv:=fun e=>rfl
      continuous_toFun:=((abstractPullbackStateBaseContinuous p base).comp continuous_subtype_val).subtype_mk _
      continuous_invFun:=((continuous_subtype_val.prodMk continuous_const).subtype_mk _).subtype_mk _ }

theorem abstractPullbackStateCovering (hp : IsCoveringMap p) (hb : Continuous base) :
    IsCoveringMap (abstractPullbackStateProjection p base) := by
  intro s
  let C := coverChart hp (base s)
  let I := CoverFiber (abstractPullbackStateProjection p base) s
  let e := abstractPullbackStateFiberHomeo p base s
  let W := base ⁻¹' C.U
  let Q := abstractPullbackStateProjection p base
  letI : DiscreteTopology (CoverFiber p (base s)) := (hp (base s)).1
  letI : DiscreteTopology I := e.symm.discreteTopology
  have hWo : IsOpen W := C.openU.preimage hb
  have hsW : s∈W := C.memU
  have hQ : Continuous Q := abstractPullbackStateProjectionContinuous p base
  let Echart := fun z : Q ⁻¹' W =>
    (⟨z.val.val.1,by change p z.val.val.1∈C.U; rw [z.val.property];exact z.property⟩ :
      p ⁻¹' C.U)
  have hEchart : Continuous Echart :=
    ((abstractPullbackStateBaseContinuous p base).comp continuous_subtype_val).subtype_mk _
  let Fwd := fun z : Q ⁻¹' W =>
    ((⟨Q z.val,z.property⟩,(e.symm (C.homeo (Echart z)).2)) : W×I)
  let back := fun w : W×I =>
    C.homeo.symm (⟨base w.1.val,w.1.property⟩,e w.2)
  have hbproj : ∀ w : W×I,p (back w).val=base w.1.val := by
    intro w
    rw [←C.proj_eq (back w)]
    change (C.homeo (C.homeo.symm (⟨base w.1.val,w.1.property⟩,e w.2))).1.val=_
    rw [C.homeo.apply_symm_apply]
  let Inv : W×I→Q ⁻¹' W := fun w=>
    ⟨⟨((back w).val,w.1.val),hbproj w⟩,w.1.property⟩
  have hback : Continuous back :=
    C.homeo.symm.continuous.comp
      (((hb.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
        (e.continuous.comp continuous_snd))
  have hFwd : Continuous Fwd :=
    ((hQ.comp continuous_subtype_val).subtype_mk _).prodMk
      (e.symm.continuous.comp (continuous_snd.comp (C.homeo.continuous.comp hEchart)))
  have hInv : Continuous Inv :=
    (((continuous_subtype_val.comp hback).prodMk
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _).subtype_mk _
  let H : (Q ⁻¹' W) ≃ₜ W×I :=
    { toFun:=Fwd,invFun:=Inv,
      left_inv:=fun z=>by
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · change (back (Fwd z)).val=z.val.val.1
          have heq : ((⟨base (Q z.val),z.property⟩ : C.U),
              e (e.symm (C.homeo (Echart z)).2))=C.homeo (Echart z) := by
            apply Prod.ext
            · apply Subtype.ext
              rw [C.proj_eq]
              exact z.val.property.symm
            · exact e.apply_symm_apply _
          change (C.homeo.symm _).val=_
          rw [heq,C.homeo.symm_apply_apply]
        · rfl
      right_inv:=fun w=>by
        apply Prod.ext
        · apply Subtype.ext;rfl
        · change e.symm (C.homeo (Echart (Inv w))).2=w.2
          have hb : Echart (Inv w)=back w := Subtype.ext rfl
          rw [hb]
          change e.symm (C.homeo (C.homeo.symm (⟨base w.1.val,w.1.property⟩,e w.2))).2=w.2
          rw [C.homeo.apply_symm_apply,e.symm_apply_apply]
      continuous_toFun:=hFwd,continuous_invFun:=hInv }
  exact ⟨inferInstance,W,hsW,hWo,hWo.preimage hQ,H,fun _=>rfl⟩

end
end HomogeneousRanders
