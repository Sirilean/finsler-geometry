import HomogeneousRanders.ActualSphereActionRelativeQuotientChart

/-! Principal local trivializations of the actual compact
group quotient by a closed subgroup. The local section is
the small horizontal exponential chart, translated to any
coset. The trivialization and inverse are explicit group
multiplications; no abstract bundle theorem is assumed. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
section
variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

structure ActualQuotientLocalSection (H:Subgroup G) (q:G⧸H) where
  U:Set (G⧸H)
  openU:IsOpen U
  memU:q∈U
  sectionMap:U→G
  continuousSection:Continuous sectionMap
  sectionIdentity:∀ y:U,(sectionMap y:G⧸H)=y.val

theorem actualQuotientLocalSection_identity (D:ActualFiniteMatrixEmbedding G)
    (H:Subgroup G) [CompactSpace H]:
    Nonempty (ActualQuotientLocalSection H ((1:G):G⧸H)):=by
  obtain ⟨C⟩:=actualRelativeGroupChart_exists D H
  obtain ⟨r,hr,O,hO,h1,e,he⟩:=actualRelativeHorizontalQuotient_chart D H C
  let s:=fun y:O=>actualMatrixGroupExp D (e.symm y).val.val
  have hs:Continuous s:=(actualMatrixGroupExp_continuous D).comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp e.symm.continuous))
  refine ⟨{
    U:=O,openU:=hO,memU:=h1,sectionMap:=s,continuousSection:=hs,
    sectionIdentity:=?_}⟩
  intro y
  change actualRelativeHorizontalQuotient D H C (e.symm y).val=y.val
  rw [←he,e.apply_symm_apply]

def actualQuotientLeftHomeomorph (H:Subgroup G) (g:G):G⧸H≃ₜG⧸H where
  toFun q:=g • q
  invFun q:=g⁻¹ • q
  left_inv q:=by simp [←mul_smul]
  right_inv q:=by simp [←mul_smul]
  continuous_toFun:=continuous_const.smul continuous_id
  continuous_invFun:=continuous_const.smul continuous_id

def actualQuotientLocalSection_translate (H:Subgroup G) (g:G)
    (S:ActualQuotientLocalSection H ((1:G):G⧸H)):ActualQuotientLocalSection H (g:G⧸H) := by
  let V := (actualQuotientLeftHomeomorph H g) '' S.U
  have hz : ∀ y:V, g⁻¹ • y.val ∈ S.U := by
    intro y
    obtain ⟨z,h,he⟩:=y.property
    change g • z=y.val at he
    rw [←he,inv_smul_smul]
    exact h
  let z : V → S.U := fun y => ⟨g⁻¹ • y.val,hz y⟩
  have hc : Continuous z := (continuous_const.smul continuous_subtype_val).subtype_mk hz
  refine ⟨V,(actualQuotientLeftHomeomorph H g).isOpenMap _ S.openU,?_,
    (fun y => g*S.sectionMap (z y)),continuous_const.mul (S.continuousSection.comp hc),?_⟩
  · refine ⟨((1:G):G⧸H),S.memU,?_⟩
    change QuotientGroup.mk (g*1) = _
    rw [mul_one]
  · intro y
    change g • ((S.sectionMap (z y):G):G⧸H)=y.val
    rw [S.sectionIdentity]
    exact smul_inv_smul g y.val

theorem actualQuotientLocalSection_exists (D:ActualFiniteMatrixEmbedding G)
    (H:Subgroup G) [CompactSpace H] (q:G⧸H):
    Nonempty (ActualQuotientLocalSection H q):=by
  obtain ⟨g,rfl⟩:=QuotientGroup.mk_surjective q
  obtain ⟨S⟩:=actualQuotientLocalSection_identity D H
  exact ⟨actualQuotientLocalSection_translate H g S⟩

def actualQuotientPrincipalTrivialization (H:Subgroup G) {q:G⧸H}
    (S:ActualQuotientLocalSection H q):
    {g:G|(g:G⧸H)∈S.U}≃ₜ(S.U×H) := by
  let f:=fun g:{g:G|(g:G⧸H)∈S.U}=> (⟨g.val,g.property⟩:S.U)
  have hf:Continuous f:=(QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _
  have hm : ∀ p:S.U×H, QuotientGroup.mk (S.sectionMap p.1*p.2.val) ∈ S.U := by
    intro p
    rw [QuotientGroup.mk_mul_of_mem _ p.2.property,S.sectionIdentity]
    exact p.1.property
  let d : S.U×H → {g:G|(g:G⧸H)∈S.U} := fun p => ⟨S.sectionMap p.1*p.2.val,hm p⟩
  refine ⟨⟨(fun g => (f g,⟨(S.sectionMap (f g))⁻¹*g.val,QuotientGroup.eq.mp (S.sectionIdentity (f g))⟩)),d,?_,?_⟩,?_,?_⟩
  · intro g
    apply Subtype.ext
    exact mul_inv_cancel_left _ _
  · intro p
    have he : f (d p) = p.1 := by
      apply Subtype.ext
      change QuotientGroup.mk (S.sectionMap p.1*p.2.val) = p.1.val
      rw [QuotientGroup.mk_mul_of_mem _ p.2.property,S.sectionIdentity]
    apply Prod.ext he
    apply Subtype.ext
    change (S.sectionMap (f (d p)))⁻¹*(S.sectionMap p.1*p.2.val)=p.2.val
    rw [he,inv_mul_cancel_left]
  · exact hf.prodMk (((S.continuousSection.comp hf).inv.mul continuous_subtype_val).subtype_mk _)
  · exact ((S.continuousSection.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk hm

end

theorem actualQuotientPrincipalTrivialization_base {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (H:Subgroup G) {q:G⧸H}
    (S:ActualQuotientLocalSection H q) (g:{g:G|(g:G⧸H)∈S.U}):
    ((actualQuotientPrincipalTrivialization H S g).1).val=(g.val:G⧸H):=rfl

end
end HomogeneousRanders
