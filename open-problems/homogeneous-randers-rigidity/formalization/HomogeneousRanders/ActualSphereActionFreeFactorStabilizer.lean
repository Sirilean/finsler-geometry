import HomogeneousRanders.ActualSphereActionNormalOrbitType

/-! If two commuting factors of an effective homogeneous
action are separately free, the product stabilizer projects
injectively into either factor. It is exactly the graph of
an isomorphism of the projected subgroups. This is the
concrete algebraic reduction in the free-factor case, without
using the homological rank-one theorem. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Topology

variable {G X:Type*} [Group G] [MulAction G X]

def actualCommutingProductHom (H K:Subgroup G) (hc:∀ h∈H,∀ k∈K,Commute h k):H×K→*G where
  toFun p:=p.1.val*p.2.val
  map_one':=by simp
  map_mul':=by
    rintro ⟨a,b⟩ ⟨c,d⟩
    change a.val*c.val*(b.val*d.val)=(a.val*b.val)*(c.val*d.val)
    rw [mul_assoc a.val,show c.val*(b.val*d.val)=(c.val*b.val)*d.val by group]
    rw [(hc c.val c.property b.val b.property).eq]
    group

def actualCommutingProductStabilizer (H K:Subgroup G)
    (hc:∀ h∈H,∀ k∈K,Commute h k) (x:X):Subgroup (H×K):=
  (MulAction.stabilizer G x).comap (actualCommutingProductHom H K hc)

def actualProductStabilizer_fst (H K:Subgroup G) (hc:∀ h∈H,∀ k∈K,Commute h k) (x:X):
    actualCommutingProductStabilizer H K hc x→*H:=
  (MonoidHom.fst H K).comp (actualCommutingProductStabilizer H K hc x).subtype

def actualProductStabilizer_snd (H K:Subgroup G) (hc:∀ h∈H,∀ k∈K,Commute h k) (x:X):
    actualCommutingProductStabilizer H K hc x→*K:=
  (MonoidHom.snd H K).comp (actualCommutingProductStabilizer H K hc x).subtype

theorem actualCommutingProductStabilizer_fstInjective (H K:Subgroup G)
    (hc:∀ h∈H,∀ k∈K,Commute h k) (x:X)
    (hKFree:∀ k∈K,k • x=x→k=1):
    Function.Injective (actualProductStabilizer_fst H K hc x):=by
  intro p q he
  have hp:p.val.1.val • (p.val.2.val • x)=x:=by
    rw [←mul_smul]; exact p.property
  have hq:q.val.1.val • (q.val.2.val • x)=x:=by
    rw [←mul_smul]; exact q.property
  change p.val.1=q.val.1 at he
  rw [he] at hp
  have hs:q.val.1.val • (p.val.2.val • x)=q.val.1.val • (q.val.2.val • x):=hp.trans hq.symm
  have hs':p.val.2.val • x=q.val.2.val • x:=by
    have h:=congrArg (fun y:X=>q.val.1.val⁻¹ • y) hs
    simpa only [inv_smul_smul] using h
  have hfix:(q.val.2.val⁻¹*p.val.2.val) • x=x:=by
    rw [mul_smul,hs',←mul_smul,inv_mul_cancel,one_smul]
  have hk:=hKFree _ (K.mul_mem (K.inv_mem q.val.2.property) p.val.2.property) hfix
  have heK:p.val.2=q.val.2:=Subtype.ext (inv_mul_eq_one.mp hk).symm
  exact Subtype.ext (Prod.ext he heK)

theorem actualCommutingProductStabilizer_sndInjective (H K:Subgroup G)
    (hc:∀ h∈H,∀ k∈K,Commute h k) (x:X)
    (hHFree:∀ h∈H,h • x=x→h=1):
    Function.Injective (actualProductStabilizer_snd H K hc x):=by
  intro p q he
  have hp:p.val.2.val • (p.val.1.val • x)=x:=by
    have h := p.property
    change (p.val.1.val*p.val.2.val) • x=x at h
    rw [(hc p.val.1.val p.val.1.property p.val.2.val p.val.2.property).eq,mul_smul] at h
    exact h
  have hq:q.val.2.val • (q.val.1.val • x)=x:=by
    have h := q.property
    change (q.val.1.val*q.val.2.val) • x=x at h
    rw [(hc q.val.1.val q.val.1.property q.val.2.val q.val.2.property).eq,mul_smul] at h
    exact h
  change p.val.2=q.val.2 at he
  rw [he] at hp
  have hs:q.val.2.val • (p.val.1.val • x)=q.val.2.val • (q.val.1.val • x):=hp.trans hq.symm
  have hs':p.val.1.val • x=q.val.1.val • x:=by
    have h:=congrArg (fun y:X=>q.val.2.val⁻¹ • y) hs
    simpa only [inv_smul_smul] using h
  have hfix:(q.val.1.val⁻¹*p.val.1.val) • x=x:=by
    rw [mul_smul,hs',←mul_smul,inv_mul_cancel,one_smul]
  have hh:=hHFree _ (H.mul_mem (H.inv_mem q.val.1.property) p.val.1.property) hfix
  have heH:p.val.1=q.val.1:=Subtype.ext (inv_mul_eq_one.mp hh).symm
  exact Subtype.ext (Prod.ext heH he)

def actualMonoidHom_rangeEquiv {A B:Type*} [Group A] [Group B] (f:A→*B)
    (hf:Function.Injective f):A≃*f.range:=
  MulEquiv.ofBijective f.rangeRestrict ⟨fun a b h=>hf (congrArg Subtype.val h),
    fun ⟨b,hb⟩=>by obtain ⟨a,ha⟩:=hb;exact ⟨a,Subtype.ext ha⟩⟩

def actualFreeFactorStabilizer_graphEquiv (H K:Subgroup G)
    (hc:∀ h∈H,∀ k∈K,Commute h k) (x:X)
    (hHFree:∀ h∈H,h • x=x→h=1) (hKFree:∀ k∈K,k • x=x→k=1):
    (actualProductStabilizer_fst H K hc x).range≃*
      (actualProductStabilizer_snd H K hc x).range:=
  (actualMonoidHom_rangeEquiv (actualProductStabilizer_fst H K hc x)
      (actualCommutingProductStabilizer_fstInjective H K hc x hKFree)).symm.trans
    (actualMonoidHom_rangeEquiv (actualProductStabilizer_snd H K hc x)
      (actualCommutingProductStabilizer_sndInjective H K hc x hHFree))

theorem actualFreeFactorStabilizer_isGraph (H K:Subgroup G)
    (hc:∀ h∈H,∀ k∈K,Commute h k) (x:X)
    (hHFree:∀ h∈H,h • x=x→h=1) (hKFree:∀ k∈K,k • x=x→k=1) (h:H) (k:K):
    (h,k)∈actualCommutingProductStabilizer H K hc x ↔
      ∃ z:(actualProductStabilizer_fst H K hc x).range,
        z.val=h ∧ (actualFreeFactorStabilizer_graphEquiv H K hc x hHFree hKFree z).val=k:=by
  let f:=actualProductStabilizer_fst H K hc x
  let g:=actualProductStabilizer_snd H K hc x
  let ef:=actualMonoidHom_rangeEquiv f (actualCommutingProductStabilizer_fstInjective H K hc x hKFree)
  let eg:=actualMonoidHom_rangeEquiv g (actualCommutingProductStabilizer_sndInjective H K hc x hHFree)
  change (h,k)∈actualCommutingProductStabilizer H K hc x↔
    ∃ z:f.range,z.val=h∧(ef.symm.trans eg z).val=k
  constructor
  · intro hp
    let p:actualCommutingProductStabilizer H K hc x:=⟨(h,k),hp⟩
    refine ⟨ef p,rfl,?_⟩
    change (eg (ef.symm (ef p))).val=k
    rw [ef.symm_apply_apply]
    rfl
  · rintro ⟨z,hz,hk⟩
    let p:=ef.symm z
    have h1:p.val.1=h:=by
      have he:=congrArg Subtype.val (ef.apply_symm_apply z)
      exact he.trans hz
    have h2:p.val.2=k:=hk
    have hp:p.val=(h,k):=Prod.ext h1 h2
    exact hp ▸ p.property

end
end HomogeneousRanders
