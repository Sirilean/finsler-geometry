import HomogeneousRanders.ActualSphereActionSquareCollapseQuotient
import HomogeneousRanders.ActualSphereActionPrincipalHomotopyLift
import HomogeneousRanders.ActualSphereActionBillerSimplyConnected

/-! The stabilizer loop-injection step for homogeneous spheres of
dimension at least three. The proof is by an actual square contraction,
not by assuming the homotopy exact sequence of a principal bundle. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContinuousMap
section
variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

end

theorem actualQuotient_eq_identity_iff {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (H:Subgroup G) (g:G):
    ((g:G):G⧸H)=((1:G):G⧸H) ↔ g∈H:=by
  constructor
  · intro h
    have hi:g⁻¹∈H:=by simpa using QuotientGroup.eq.mp h
    simpa using H.inv_mem hi
  · intro h
    apply QuotientGroup.eq.mpr
    simpa using H.inv_mem h

theorem actualSphereQuotient_basedNullHomotopy {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {n:ℕ} (hn:2<n)
    (D:ActualFiniteMatrixEmbedding G) (H:Subgroup G) [CompactSpace H] [T2Space (G⧸H)]
    (E:(G⧸H)≃ₜRoundSphereType n)
    (F:RoundSphereType 2→G⧸H) (hF:Continuous F)
    (hPole:F actualSquareCollapsePole=((1:G):G⧸H)):
    ∃ B:unitInterval×RoundSphereType 2→G⧸H,Continuous B∧
      (∀ x,B (0,x)=F x)∧(∀ x,B (1,x)=((1:G):G⧸H))∧
      ∀ t,B (t,actualSquareCollapsePole)=((1:G):G⧸H):=by
  let f:C(RoundSphereType 2,RoundSphereType n):=⟨E∘F,E.continuous.comp hF⟩
  obtain ⟨z,⟨K⟩⟩:=actualSphere_lowerDimension_nullHomotopic hn f
  let k:=fun p:unitInterval×RoundSphereType 2=>E.symm (K p)
  have hk:Continuous k:=E.symm.continuous.comp K.continuous
  have hk0:∀ x,k (0,x)=F x:=by
    intro x
    change E.symm (K (0,x))=F x
    exact (congrArg E.symm (K.map_zero_left x)).trans (E.symm_apply_apply (F x))
  have hk1:∀ x,k (1,x)=E.symm z:=by
    intro x
    change E.symm (K (1,x))=E.symm z
    exact congrArg E.symm (K.map_one_left x)
  let pathAtPole:=fun p:unitInterval×PUnit.{1}=>k (p.1,actualSquareCollapsePole)
  have hpath:Continuous pathAtPole:=hk.comp (continuous_fst.prodMk continuous_const)
  obtain ⟨L,hLc,hLbase,hL0,_⟩:=actualQuotientHomotopyLift D H pathAtPole hpath
    (fun _:PUnit.{1}=>(1:G)) continuous_const (fun _=>by rw [show pathAtPole (0,PUnit.unit)=
      k (0,actualSquareCollapsePole) from rfl,hk0,hPole])
  let g:=fun t:unitInterval=>L (t,PUnit.unit)
  have hg:Continuous g:=hLc.comp (continuous_id.prodMk continuous_const)
  have hg0:g 0=1:=hL0 _
  have hgb:∀ t,(g t:G⧸H)=k (t,actualSquareCollapsePole):=fun t=>hLbase (t,PUnit.unit)
  refine ⟨fun p=>(g p.1)⁻¹ • k p,((hg.comp continuous_fst).inv).smul hk,?_,?_,?_⟩
  · intro x
    change (g 0)⁻¹ • k (0,x)=_
    rw [hg0,inv_one,one_smul,hk0]
  · intro x
    change (g 1)⁻¹ • k (1,x)=_
    rw [hk1,←hk1 actualSquareCollapsePole,←hgb]
    change (((g 1)⁻¹*g 1:G):G⧸H)=_
    rw [inv_mul_cancel]
  · intro t
    change (g t)⁻¹ • k (t,actualSquareCollapsePole)=_
    rw [←hgb]
    change (((g t)⁻¹*g t:G):G⧸H)=_
    rw [inv_mul_cancel]

theorem actualSphereQuotient_boundaryLift_into_stabilizer {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {n:ℕ} (hn:2<n)
    (D:ActualFiniteMatrixEmbedding G) (H:Subgroup G) [CompactSpace H] [T2Space (G⧸H)]
    (E:(G⧸H)≃ₜRoundSphereType n)
    (U:unitInterval×unitInterval→G) (hU:Continuous U)
    (hUB:∀ p,actualSquareBoundary p→U p∈H):
    ∃ V:unitInterval×unitInterval→H,Continuous V∧
      ∀ p,actualSquareBoundary p→(V p:G)=U p:=by
  let F:=fun p:unitInterval×unitInterval=>(U p:G⧸H)
  have hF:Continuous F:=QuotientGroup.continuous_mk.comp hU
  obtain ⟨f,hf,hfEq,hfPole⟩:=actualSquareCollapse_descend F hF ((1:G):G⧸H)
    (fun p hp=>(actualQuotient_eq_identity_iff H (U p)).mpr (hUB p hp))
  obtain ⟨B,hB,hB0,hB1,hBpole⟩:=actualSphereQuotient_basedNullHomotopy hn D H E f hf hfPole
  let C:=fun p:unitInterval×(unitInterval×unitInterval)=>B (p.1,actualSquareCollapse p.2)
  have hC:Continuous C:=hB.comp (continuous_fst.prodMk (actualSquareCollapse_continuous.comp continuous_snd))
  have hInit:∀ p,(U p:G⧸H)=C (0,p):=by
    intro p
    change F p=B (0,actualSquareCollapse p)
    rw [hB0,hfEq]
  obtain ⟨L,hLc,hLbase,hL0,hLstat⟩:=actualQuotientHomotopyLift D H C hC U hU hInit
  have hTerm:∀ p,L (1,p)∈H:=by
    intro p
    apply (actualQuotient_eq_identity_iff H _).mp
    rw [hLbase]
    exact hB1 _
  refine ⟨fun p=>⟨L (1,p),hTerm p⟩,
    (hLc.comp (continuous_const.prodMk continuous_id)).subtype_mk _,?_⟩
  intro p hp
  change L (1,p)=U p
  apply hLstat p _ 1
  intro t
  change B (t,actualSquareCollapse p)=B (0,actualSquareCollapse p)
  rw [(actualSquareCollapse_boundary_iff p).mpr hp,hBpole,hBpole]

theorem actualSphereQuotient_stabilizer_loop_injective {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {n:ℕ} (hn:2<n)
    (D:ActualFiniteMatrixEmbedding G) (H:Subgroup G) [CompactSpace H] [T2Space (G⧸H)]
    (E:(G⧸H)≃ₜRoundSphereType n)
    (γ:Path (1:H) 1)
    (hγ:(γ.map continuous_subtype_val).Homotopic (Path.refl (1:G))):
    γ.Homotopic (Path.refl (1:H)):=by
  obtain ⟨U⟩:=hγ
  have hUB:∀ p:unitInterval×unitInterval,actualSquareBoundary p→U p∈H:=by
    rintro ⟨s,t⟩ (hs|hs|ht|ht)
    · change s=0 at hs; subst s
      have he : U (0,t) = (γ t).val := U.map_zero_left t
      rw [he];exact (γ t).property
    · change s=1 at hs; subst s
      have he : U (1,t) = 1 := U.map_one_left t
      rw [he];exact H.one_mem
    · change t=0 at ht; subst t
      have he : U (s,0) = (γ 0).val := U.prop' s 0 (Or.inl rfl)
      rw [he]; exact (γ 0).property
    · change t=1 at ht; subst t
      have he : U (s,1) = (γ 1).val := U.prop' s 1 (Or.inr rfl)
      rw [he]; exact (γ 1).property
  obtain ⟨V,hV,hVB⟩:=actualSphereQuotient_boundaryLift_into_stabilizer hn D H E U U.continuous hUB
  refine ⟨{toFun:=V,continuous_toFun:=hV,map_zero_left:=?_,map_one_left:=?_,prop':=?_}⟩
  · intro t
    apply Subtype.ext
    exact (hVB (0,t) (Or.inl rfl)).trans (U.map_zero_left t)
  · intro t
    apply Subtype.ext
    exact (hVB (1,t) (Or.inr (Or.inl rfl))).trans (U.map_one_left t)
  · intro s t ht
    apply Subtype.ext
    rcases ht with ht|ht
    · subst t
      exact (hVB (s,0) (Or.inr (Or.inr (Or.inl rfl)))).trans (U.prop' s 0 (Or.inl rfl))
    · subst t
      exact (hVB (s,1) (Or.inr (Or.inr (Or.inr rfl)))).trans (U.prop' s 1 (Or.inr rfl))

end
end HomogeneousRanders
