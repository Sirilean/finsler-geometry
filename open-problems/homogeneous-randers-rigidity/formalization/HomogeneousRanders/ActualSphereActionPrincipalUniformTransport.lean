import HomogeneousRanders.ActualSphereActionPrincipalQuotientLocal

/-! Uniform small-time transport for homotopies into a
homogeneous quotient. Compactness of the actual total group
gives a time step valid simultaneously for all choices of
the starting lift. A local section at the identity coset
then transports a lift by explicit group multiplication. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
section
variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

end

theorem actualQuotientLocalSection_normalized {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (H:Subgroup G)
    (S:ActualQuotientLocalSection H ((1:G):G⧸H)):
    ∃ s:S.U→G,Continuous s∧
      (∀ y:S.U,(s y:G⧸H)=y.val)∧s ⟨(1:G),S.memU⟩=1:=by
  let e:=S.sectionMap ⟨(1:G),S.memU⟩
  have he:e∈H:=by
    have h:=S.sectionIdentity ⟨(1:G),S.memU⟩
    have hi:e⁻¹∈H:=by
      simpa using QuotientGroup.eq.mp h
    simpa using H.inv_mem hi
  let s:=fun y:S.U=>S.sectionMap y*e⁻¹
  refine ⟨s,S.continuousSection.mul continuous_const,?_,?_⟩
  · intro y
    rw [show s y=S.sectionMap y*e⁻¹ from rfl,QuotientGroup.mk_mul_of_mem _ (H.inv_mem he)]
    exact S.sectionIdentity y
  · simp [s,e]

theorem actualQuotientUniformTransport_step {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {X:Type*} [TopologicalSpace X] [CompactSpace X]
    (H:Subgroup G) [T2Space (G⧸H)]
    (U:Set (G⧸H)) (hU:IsOpen U) (h1:((1:G):G⧸H)∈U)
    (F:unitInterval×X→G⧸H) (hF:Continuous F):
    ∃ δ:ℝ,0<δ ∧ ∀ (a b:unitInterval) (x:X) (g:G),
      (g:G⧸H)=F (a,x)→|b.val-a.val|<δ→g⁻¹ • F (b,x)∈U:=by
  let Z:=G×(unitInterval×(unitInterval×X))
  let base:=fun p:Z=>F (p.2.1,p.2.2.2)
  let next:=fun p:Z=>F (p.2.2.1,p.2.2.2)
  have hb:Continuous base:=hF.comp ((continuous_fst.comp continuous_snd).prodMk
    (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hn:Continuous next:=hF.comp ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
    (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  let R:Set Z:={p|(p.1:G⧸H)=base p}
  have hR:IsClosed R:=isClosed_eq (QuotientGroup.continuous_mk.comp continuous_fst) hb
  let bad:Set Z:=R∩{p|p.1⁻¹ • next p∉U}
  have hBad:IsClosed bad:=hR.inter (hU.isClosed_compl.preimage
    ((continuous_inv.comp continuous_fst).smul hn))
  have hK:IsCompact bad:=hBad.isCompact
  let distT:=fun p:Z=>|p.2.2.1.val-p.2.1.val|
  have hDist:Continuous distT:=((continuous_subtype_val.comp
    (continuous_fst.comp (continuous_snd.comp continuous_snd))).sub
    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).abs
  have hPos:∀ p∈bad,0<distT p:=by
    intro p hp
    apply lt_of_le_of_ne (abs_nonneg _)
    intro hzero
    have ht:p.2.2.1=p.2.1:=Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp hzero.symm))
    have he:next p=base p:=by exact congrArg (fun t:unitInterval=>F (t,p.2.2.2)) ht
    apply hp.2
    rw [he,←hp.1]
    change ((p.1⁻¹*p.1:G):G⧸H)∈U
    rw [inv_mul_cancel]
    exact h1
  by_cases hEmpty:bad=∅
  · refine ⟨1,by norm_num,?_⟩
    intro a b x g hbase hdist
    by_contra hn
    have hp: (g,a,b,x)∈bad:=⟨hbase,hn⟩
    rw [hEmpty] at hp
    exact hp
  obtain ⟨p,hp,hmin⟩:=hK.exists_isMinOn (Set.nonempty_iff_ne_empty.mpr hEmpty) hDist.continuousOn
  refine ⟨distT p,hPos p hp,?_⟩
  intro a b x g hbase hdist
  by_contra hn
  have hb':(g,a,b,x)∈bad:=⟨hbase,hn⟩
  exact (not_lt_of_ge (hmin hb')) hdist

theorem actualQuotientTransport_continuous {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {Y:Type*} [TopologicalSpace Y]
    (H:Subgroup G) (S:ActualQuotientLocalSection H ((1:G):G⧸H))
    (s:S.U→G) (hs:Continuous s) (hSec:∀ y:S.U,(s y:G⧸H)=y.val)
    (l:Y→G) (b:Y→G⧸H) (hl:Continuous l) (hb:Continuous b)
    (hNear:∀ y,(l y)⁻¹ • b y∈S.U):
    ∃ L:Y→G,Continuous L∧(∀ y,(L y:G⧸H)=b y)∧
      ∀ y,L y=l y*s ⟨(l y)⁻¹ • b y,hNear y⟩:=by
  let f:=fun y:Y=> (⟨(l y)⁻¹ • b y,hNear y⟩:S.U)
  let L:=fun y:Y=>l y*s (f y)
  have hf:Continuous f:=((hl.inv.smul hb).subtype_mk _)
  refine ⟨L,hl.mul (hs.comp hf),?_,fun _=>rfl⟩
  intro y
  change l y • ((s (f y):G):G⧸H)=b y
  rw [hSec,show (f y).val=(l y)⁻¹ • b y from rfl,←mul_smul,mul_inv_cancel,one_smul]

end
end HomogeneousRanders
