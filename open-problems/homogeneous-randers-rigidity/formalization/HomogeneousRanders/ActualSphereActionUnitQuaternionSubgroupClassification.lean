import HomogeneousRanders.ActualSphereActionQuaternionAxisComplex

/-! Closed connected unit-quaternion subgroups are trivial,
contained in a literal unit circle, or the entire group.
For a compact simply connected subgroup the circle case is
trivial as well. The proof uses the actual matrix directions,
exponential generation and explicit noncontractible circle loop. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology

theorem actualSU2DirectionLine_normalize (v:Vec (Fin 3)) (hv:v≠0):
    ∃ u:Vec (Fin 3),dot u u=1∧Submodule.span ℝ {v}=Submodule.span ℝ {u}:=by
  let r:=Real.sqrt (dot v v)
  have hdot:=roundDotSelfPositive v hv
  have hr:0<r:=Real.sqrt_pos.mpr hdot
  let u:=r⁻¹ • v
  have hu:dot u u=1:=by
    unfold u
    rw [dotSmulLeft,dotSmulRight]
    field_simp [hr.ne']
    nlinarith [Real.sq_sqrt hdot.le]
  have hV:v=r • u:=by
    simp only [u,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  refine ⟨u,hu,le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rw [singleton_subset_iff]
    exact Submodule.mem_span_singleton.mpr ⟨r,hV.symm⟩
  · apply Submodule.span_le.mpr
    rw [singleton_subset_iff]
    exact Submodule.mem_span_singleton.mpr ⟨r⁻¹,rfl⟩

theorem actualUnitQuaternion_closedConnectedSubgroup_classify
    (S:Subgroup ActualUnitQuaternion) [CompactSpace S] [ConnectedSpace S]:
    S=⊥ ∨ (∃ (u:Vec (Fin 3)) (hu:dot u u=1),S≤actualQuaternionAxisGroup u hu) ∨ S=⊤:=by
  rcases actualUnitQuaternionDirectionIm_classify S with h0|⟨v,hv,hLine⟩|hAll
  · exact Or.inl (actualUnitQuaternionSubgroup_zeroDirections S h0)
  · obtain ⟨u,hu,hE⟩:=actualSU2DirectionLine_normalize v hv
    refine Or.inr (Or.inl ⟨u,hu,actualUnitQuaternionSubgroup_axisDirections S u hu ?_⟩)
    rw [hLine,hE]
  · exact Or.inr (Or.inr (actualUnitQuaternionSubgroup_fullDirections S hAll))

theorem actualUnitQuaternion_compactSimplyConnectedSubgroup_classify
    (S:Subgroup ActualUnitQuaternion) [CompactSpace S] [SimplyConnectedSpace S]:
    S=⊥ ∨ S=⊤:=by
  rcases actualUnitQuaternion_closedConnectedSubgroup_classify S with h0|⟨u,hu,hS⟩|h1
  · exact Or.inl h0
  · exact Or.inl (actualQuaternionAxisSubgroup_simplyConnected_trivial S u hu hS)
  · exact Or.inr h1

end
end HomogeneousRanders
