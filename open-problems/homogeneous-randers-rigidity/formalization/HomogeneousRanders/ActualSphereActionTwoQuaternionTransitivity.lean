import HomogeneousRanders.ActualSphereActionUnitQuaternionDimension

/-! Actual low-dimensional free factor exclusion. If S³×S³
acts smoothly and transitively on a sphere and the second
factor acts freely, that factor must itself be transitive.
The only alternative from the explicit stabilizer classification
would be a trivial stabilizer, hence sphere dimension six and
an impossible homeomorphism with the two-quaternion product.
All topology used in the exclusion is proved in the preceding
four-dimensional no-retraction source chain. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff

theorem actualMatrixRestrictedDirections_trivial
    {G:Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (D:ActualFiniteMatrixEmbedding G) (S:Subgroup G) [CompactSpace S] (hS:S=⊥):
    actualMatrixRestrictedDirections D S=⊥:=by
  apply le_antisymm _ bot_le
  intro v hv
  have hExp:∀ t:ℝ,actualMatrixGroupExp D (t • v)=1:=by
    intro t
    have h:=actualMatrixRestrictedDirections_exp_mem D S
      ((actualMatrixRestrictedDirections D S).smul_mem t hv)
    rw [hS] at h
    exact Subgroup.mem_bot.mp h
  have hM:(fun t:ℝ=>NormedSpace.exp ℝ (t • v.val))=fun _=>(1:D.A):=by
    funext t
    have h:=actualMatrixGroupExp_value D (t • v)
    rw [hExp,map_one] at h
    exact h.symm
  have hd:=actualMatrixExpCurve_derivative v.val
  rw [hM] at hd
  exact (Submodule.mem_bot (R := ℝ)).mpr (Subtype.ext (hd.unique (hasDerivAt_const _ _)))

variable {n:ℕ} [MulAction ActualTwoQuat (RoundSphereType n)]

theorem actualTwoQuat_freeFactor_transitive (hn:2<n)
    (x:RoundSphereType n) [CompactSpace (MulAction.stabilizer ActualTwoQuat x)]
    (E:(ActualTwoQuat⧸MulAction.stabilizer ActualTwoQuat x)≃ₜRoundSphereType n)
    (hE:∀ g:ActualTwoQuat,E (g:ActualTwoQuat⧸MulAction.stabilizer ActualTwoQuat x)=g • x)
    (hNorth:x=actualNorthSpherePole n)
    (hFree:∀ q:ActualUnitQuaternion,((1,q):ActualTwoQuat) • x=x→q=1)
    (hOrbit:∀ y:RoundSphereType n,∃ g:ActualTwoQuat,g • x=y)
    (hc:Continuous (fun g:ActualTwoQuat=>g • x))
    (hF:ContDiff ℝ 1 (actualSphereOrbitExp
      (actualMatrixEmbedding_product actualUnitQuaternionEmbedding actualUnitQuaternionEmbedding) x))
    (A:ActualTwoQuat→Vec (Fin (n+1))→Vec (Fin (n+1)))
    (hAct:∀ g (y:RoundSphereType n),A g y.val=(g • y).val)
    (hDiff:∀ g,DifferentiableAt ℝ (A g) x.val):
    ∀ y:RoundSphereType n,∃ q:ActualUnitQuaternion,((1,q):ActualTwoQuat) • x=y:=by
  let S:=MulAction.stabilizer ActualTwoQuat x
  let D:=actualMatrixEmbedding_product actualUnitQuaternionEmbedding actualUnitQuaternionEmbedding
  letI:T2Space (ActualTwoQuat⧸S):=E.isEmbedding.t2Space
  letI:SimplyConnectedSpace S:=actualSphereStabilizer_simplyConnected hn D S E
  let f:=actualTwoQuatStabilizerFst x
  have hf:Function.Injective f:=actualTwoQuatStabilizerFst_injective x hFree
  have hfc:Continuous f:=continuous_fst.comp continuous_subtype_val
  let e:=actualMonoidHom_rangeEquiv f hf
  have hec:Continuous e:=hfc.subtype_mk _
  have hCompact:IsCompact (f.range:Set ActualUnitQuaternion):=by
    change IsCompact (Set.range f)
    exact isCompact_range hfc
  letI:CompactSpace f.range:=isCompact_iff_compactSpace.mp hCompact
  let H:S≃ₜf.range:=(show Continuous e.toEquiv from hec).homeoOfEquivCompactToT2
  letI:SimplyConnectedSpace f.range:=actualHomeomorph_simplyConnected H.symm
  rcases actualUnitQuaternion_compactSimplyConnectedSubgroup_classify f.range with h0|h1
  · exfalso
    have hS:S=⊥:=by
      apply le_antisymm _ bot_le
      intro g hg
      let s:S:=⟨g,hg⟩
      have hs:f s=1:=by
        apply Subgroup.mem_bot.mp
        rw [←h0]
        exact ⟨s,rfl⟩
      have he:s=1:=hf (by simpa using hs)
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val he)
    have hdim:=actualSphereGroup_dimension_formula D x E hE hNorth hF A hAct hDiff
    rw [actualTwoQuatDirection_finrank,actualMatrixRestrictedDirections_trivial D S hS,
      finrank_bot,add_zero] at hdim
    have hn6:3<n:=by omega
    have hi:Function.Injective (fun g:ActualTwoQuat=>g • x):=by
      intro g h he
      change g • x = h • x at he
      have hfix:(h⁻¹*g) • x=x:=by
        rw [mul_smul,he,←mul_smul,inv_mul_cancel,one_smul]
      have hm:h⁻¹*g∈S:=hfix
      rw [hS] at hm
      exact (inv_mul_eq_one.mp (Subgroup.mem_bot.mp hm)).symm
    let equiv:=Equiv.ofBijective (fun g:ActualTwoQuat=>g • x) ⟨hi,fun y=>hOrbit y⟩
    exact actualTwoQuat_not_highSphere hn6 ⟨(show Continuous equiv from hc).homeoOfEquivCompactToT2⟩
  · intro y
    obtain ⟨g,rfl⟩:=hOrbit y
    have hg:g.1∈f.range:=by rw [h1];exact Subgroup.mem_top _
    obtain ⟨s,hs⟩:=hg
    have hs1:s.val.1=g.1:=hs
    let q:=g.2*s.val.2⁻¹
    refine ⟨q,?_⟩
    have hEq:((1,q):ActualTwoQuat)=g*s.val⁻¹:=by
      apply Prod.ext
      · change 1=g.1*s.val.1⁻¹
        rw [hs1,mul_inv_cancel]
      · rfl
    rw [hEq,mul_smul,show s.val⁻¹ • x=x from S.inv_mem s.property]

end
end HomogeneousRanders
