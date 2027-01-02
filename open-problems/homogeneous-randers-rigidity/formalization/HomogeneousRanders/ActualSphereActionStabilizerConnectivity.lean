import HomogeneousRanders.ActualSphereActionStabilizerLoopInjection

/-! The actual compact stabilizer over a simply connected quotient is
path connected when the total group is path connected.
If the total group is additionally simply connected and the quotient
is a sphere of dimension > 2, then the stabilizer itself is simply
connected. These follow from the explicit relative lifting and
boundary filling constructions. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem actualStabilizer_path_between [PathConnectedSpace G]
    (D:ActualFiniteMatrixEmbedding G) (H:Subgroup G) [CompactSpace H]
    [T2Space (G⧸H)] [SimplyConnectedSpace (G⧸H)] (a b:H):
    Nonempty (Path a b):=by
  obtain ⟨x,hx⟩:=pathConnectedSpace_iff_eq.mp (inferInstance:PathConnectedSpace G)
  have ha:Joined x (a:G):=by
    change (a:G)∈pathComponent x
    rw [hx]
    exact Set.mem_univ _
  have hb:Joined x (b:G):=by
    change (b:G)∈pathComponent x
    rw [hx]
    exact Set.mem_univ _
  obtain ⟨p⟩:=ha.symm.trans hb
  have he:((a:G):G⧸H)=((b:G):G⧸H):=
    ((actualQuotient_eq_identity_iff H a).mpr a.property).trans
      ((actualQuotient_eq_identity_iff H b).mpr b.property).symm
  let base:Path (((a:G):G⧸H)) (((b:G):G⧸H)):=p.map QuotientGroup.continuous_mk
  let c:Path (((a:G):G⧸H)) (((b:G):G⧸H)):=
    {toFun:=fun _=>((1:G):G⧸H)
     continuous_toFun:=continuous_const
     source':=((actualQuotient_eq_identity_iff H a).mpr a.property).symm
     target':=((actualQuotient_eq_identity_iff H b).mpr b.property).symm}
  obtain ⟨K⟩:=SimplyConnectedSpace.paths_homotopic base c
  obtain ⟨L,hLc,hLbase,hL0,hLstat⟩:=actualQuotientHomotopyLift D H K K.continuous p p.continuous
    (fun t=>(K.map_zero_left t).symm)
  have hTerm:∀ t,L (1,t)∈H:=by
    intro t
    apply (actualQuotient_eq_identity_iff H _).mp
    exact (hLbase (1,t)).trans (K.map_one_left t)
  have hA:L (1,0)=a:=by
    trans p 0
    · apply hLstat 0 _ 1
      intro s
      exact (K.prop' s 0 (Or.inl rfl)).trans (K.prop' 0 0 (Or.inl rfl)).symm
    · exact p.source
  have hB:L (1,1)=b:=by
    trans p 1
    · apply hLstat 1 _ 1
      intro s
      exact (K.prop' s 1 (Or.inr rfl)).trans (K.prop' 0 1 (Or.inr rfl)).symm
    · exact p.target
  refine ⟨{
    toFun:=fun t=>⟨L (1,t),hTerm t⟩,
    continuous_toFun:=(hLc.comp (continuous_const.prodMk continuous_id)).subtype_mk _,
    source':=Subtype.ext hA,target':=Subtype.ext hB}⟩

theorem actualStabilizer_pathConnected [PathConnectedSpace G]
    (D:ActualFiniteMatrixEmbedding G) (H:Subgroup G) [CompactSpace H]
    [T2Space (G⧸H)] [SimplyConnectedSpace (G⧸H)]:PathConnectedSpace H:=by
  apply pathConnectedSpace_iff_eq.mpr
  refine ⟨1,?_⟩
  ext h
  exact ⟨fun _=>Set.mem_univ _,fun _=>actualStabilizer_path_between D H 1 h⟩

theorem actualSphereStabilizer_simplyConnected {n:ℕ} (hn:2<n)
    [SimplyConnectedSpace G]
    (D:ActualFiniteMatrixEmbedding G) (H:Subgroup G) [CompactSpace H] [T2Space (G⧸H)]
    (E:(G⧸H)≃ₜRoundSphereType n):SimplyConnectedSpace H:=by
  letI:=sphereCoordinateSimplyConnected n (by omega)
  letI:=actualHomeomorph_simplyConnected E
  letI:=actualStabilizer_pathConnected D H
  apply simply_connected_iff_paths_homotopic'.mpr
  refine ⟨inferInstance,?_⟩
  intro a b p q
  obtain ⟨U⟩:=SimplyConnectedSpace.paths_homotopic (p.map continuous_subtype_val)
    (q.map continuous_subtype_val)
  have hUB:∀ r:unitInterval×unitInterval,actualSquareBoundary r→U r∈H:=by
    rintro ⟨s,t⟩ (hs|hs|ht|ht)

    · change s=0 at hs; subst s
      have he : U (0,t) = (p t).val := U.map_zero_left t
      rw [he];exact (p t).property
    · change s=1 at hs; subst s
      have he : U (1,t) = (q t).val := U.map_one_left t
      rw [he];exact (q t).property
    · change t=0 at ht; subst t
      have he : U (s,0) = (p 0).val := U.prop' s 0 (Or.inl rfl)
      rw [he]; exact (p 0).property
    · change t=1 at ht; subst t
      have he : U (s,1) = (p 1).val := U.prop' s 1 (Or.inr rfl)
      rw [he]; exact (p 1).property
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
