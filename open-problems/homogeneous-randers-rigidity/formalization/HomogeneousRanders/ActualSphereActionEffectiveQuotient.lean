import HomogeneousRanders.ActualSphereActionIsometryGroup
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Homeomorph.Lemmas

/-! General faithful quotient and homogeneous-space topology
for the actual compact transformation group once its topology
has been constructed. These are separate, proved consequences
of the action, not a compact-Lie or representation classification. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Topology

abbrev ActualActionKernel (G X:Type*) [Group G] [MulAction G X]:Subgroup G:=
  (MulAction.toPermHom G X).ker

theorem actualActionKernel_mem_iff (G X:Type*) [Group G] [MulAction G X] (g:G):
    g∈ActualActionKernel G X↔∀ x:X,g • x=x:=by
  constructor
  · intro hg x
    change MulAction.toPermHom G X g=1 at hg
    have h:=congrArg (fun P:Equiv.Perm X=>P x) hg
    simpa using h
  · intro hg
    change MulAction.toPermHom G X g=1
    ext x
    simpa using hg x

theorem actualActionKernel_closed (G X:Type*) [Group G] [MulAction G X]
    [TopologicalSpace G] [TopologicalSpace X] [T2Space X] [ContinuousSMul G X]:
    IsClosed ((ActualActionKernel G X):Set G):=by
  have he:((ActualActionKernel G X):Set G)=⋂ x:X,{g:G | g • x=x}:=by
    ext g;rw [Set.mem_iInter];exact actualActionKernel_mem_iff G X g
  rw [he]
  exact isClosed_iInter fun x=>isClosed_eq (continuous_id.smul continuous_const) continuous_const

def actualEffectivePermHom (G X:Type*) [Group G] [MulAction G X]:
    (G ⧸ ActualActionKernel G X)→*Equiv.Perm X:=
  QuotientGroup.kerLift (MulAction.toPermHom G X)

theorem actualEffectivePermHom_injective (G X:Type*) [Group G] [MulAction G X]:
    Function.Injective (actualEffectivePermHom G X):=
  QuotientGroup.kerLift_injective (MulAction.toPermHom G X)

theorem actualEffectivePermHom_mk (G X:Type*) [Group G] [MulAction G X] (g:G) (x:X):
    actualEffectivePermHom G X (g:G ⧸ ActualActionKernel G X) x=g • x:=by
  simp [actualEffectivePermHom]

def actualEffectiveMulAction (G X:Type*) [Group G] [MulAction G X]:
    MulAction (G ⧸ ActualActionKernel G X) X where
  smul:=fun q x=>actualEffectivePermHom G X q x
  one_smul:=fun x=>by change actualEffectivePermHom G X 1 x=x;rw [map_one];rfl
  mul_smul:=fun a b x=>by change actualEffectivePermHom G X (a*b) x=actualEffectivePermHom G X a (actualEffectivePermHom G X b x);rw [map_mul];rfl

theorem actualEffectiveAction_faithful (G X:Type*) [Group G] [MulAction G X]:
    letI:=actualEffectiveMulAction G X
    FaithfulSMul (G ⧸ ActualActionKernel G X) X:=by
  letI:=actualEffectiveMulAction G X
  constructor
  intro a b hab
  apply actualEffectivePermHom_injective G X
  ext x
  exact hab x

theorem actualEffectiveAction_transitive (G X:Type*) [Group G] [MulAction G X]
    (h:∀ x y:X,∃ g:G,g • x=y):
    letI:=actualEffectiveMulAction G X
    ∀ x y:X,∃ q:G ⧸ ActualActionKernel G X,q • x=y:=by
  letI:=actualEffectiveMulAction G X
  intro x y
  obtain ⟨g,hg⟩:=h x y
  exact ⟨(g:G ⧸ ActualActionKernel G X),(actualEffectivePermHom_mk G X g x).trans hg⟩

theorem actualActionStabilizer_closed {G X:Type*} [Group G] [MulAction G X]
    [TopologicalSpace G] [TopologicalSpace X] [T2Space X] [ContinuousSMul G X] (x:X):
    IsClosed ((MulAction.stabilizer G x):Set G):=
  isClosed_eq (continuous_id.smul continuous_const) continuous_const

theorem actualActionStabilizer_no_normal_kernel {G X:Type*} [Group G] [MulAction G X]
    (hTrans:∀ x y:X,∃ g:G,g • x=y) (x:X)
    (N:Subgroup G) [N.Normal] (hN:N≤MulAction.stabilizer G x):
    N≤ActualActionKernel G X:=by
  intro a ha
  apply (actualActionKernel_mem_iff G X a).mpr
  intro y
  obtain ⟨g,rfl⟩:=hTrans x y
  have hga:g⁻¹*a*g∈N:=Subgroup.Normal.conj_mem' inferInstance a ha g
  have hfix:(g⁻¹*a*g) • x=x:=hN hga
  calc
    a • (g • x)=(a*g) • x:=by rw [mul_smul]
    _=(g*(g⁻¹*a*g)) • x:=by congr 1;group
    _=g • x:=by rw [mul_smul,hfix]

theorem actualActionStabilizer_coreFree {G X:Type*} [Group G] [MulAction G X] [FaithfulSMul G X]
    (hTrans:∀ x y:X,∃ g:G,g • x=y) (x:X)
    (N:Subgroup G) [N.Normal] (hN:N≤MulAction.stabilizer G x):
    N=⊥:=by
  apply le_antisymm _ bot_le
  intro a ha
  have hK:=actualActionStabilizer_no_normal_kernel hTrans x N hN ha
  have hfix:= (actualActionKernel_mem_iff G X a).mp hK
  have he:a=1:=eq_of_smul_eq_smul fun y=>by rw [hfix,one_smul]
  exact he

theorem actualOrbitQuotient_continuous {G X:Type*} [Group G] [MulAction G X]
    [TopologicalSpace G] [TopologicalSpace X] [ContinuousSMul G X] (x:X):
    Continuous (MulAction.ofQuotientStabilizer G x):=by
  apply (QuotientGroup.isQuotientMap_mk (MulAction.stabilizer G x)).continuous_iff.mpr
  simpa [Function.comp_def] using (continuous_id.smul continuous_const : Continuous fun g:G=>g • x)

def actualCompactHomogeneousSpaceHomeomorph {G X:Type*} [Group G] [MulAction G X]
    [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X] [T2Space X] [ContinuousSMul G X]
    (x:X) (hTrans:∀ x y:X,∃ g:G,g • x=y):
    (G ⧸ MulAction.stabilizer G x) ≃ₜ X:=by
  let E:=Equiv.ofBijective (MulAction.ofQuotientStabilizer G x)
    ⟨MulAction.injective_ofQuotientStabilizer G x,by
      intro y
      obtain ⟨g,hg⟩:=hTrans x y
      exact ⟨(g:G ⧸ MulAction.stabilizer G x),by simpa using hg⟩⟩
  exact (show Continuous E from actualOrbitQuotient_continuous x).homeoOfEquivCompactToT2

theorem actualCompactHomogeneousSpaceHomeomorph_mk {G X:Type*} [Group G] [MulAction G X]
    [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X] [T2Space X] [ContinuousSMul G X]
    (x:X) (hTrans:∀ x y:X,∃ g:G,g • x=y) (g:G):
    actualCompactHomogeneousSpaceHomeomorph x hTrans (g:G ⧸ MulAction.stabilizer G x)=g • x:=by
  rfl

theorem actualCompactHomogeneousSpaceHomeomorph_equivariant {G X:Type*} [Group G] [MulAction G X]
    [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X] [T2Space X] [ContinuousSMul G X]
    (x:X) (hTrans:∀ x y:X,∃ g:G,g • x=y) (g:G) (q:G ⧸ MulAction.stabilizer G x):
    actualCompactHomogeneousSpaceHomeomorph x hTrans (g • q)=g • actualCompactHomogeneousSpaceHomeomorph x hTrans q:=
  MulAction.ofQuotientStabilizer_smul G x g q

end
end HomogeneousRanders
