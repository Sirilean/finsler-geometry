import HomogeneousRanders.ActualSphereActionBillerHypotheses

/-! The actual homogeneous quotient is simply connected,
which rules out the exceptional nonsimplyconnected homology
sphere in the standard-action theorem. The statement is
obtained by transporting the already established sphere
path homotopies through the actual orbit homeomorphism. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Topology

theorem actualHomeomorph_simplyConnected {X Y:Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [SimplyConnectedSpace Y] (e:X≃ₜY):
    SimplyConnectedSpace X:=by
  apply simply_connected_iff_paths_homotopic'.mpr
  refine ⟨e.symm.surjective.pathConnectedSpace e.symm.continuous,?_⟩
  intro a b p q
  obtain ⟨H⟩:=SimplyConnectedSpace.paths_homotopic
    (p.map e.continuous) (q.map e.continuous)
  refine ⟨{toFun:=fun z=>e.symm (H z),continuous_toFun:=e.symm.continuous.comp H.continuous, map_zero_left:=?_,map_one_left:=?_,prop':=?_}⟩
  · intro t
    refine (congrArg e.symm (H.map_zero_left t)).trans ?_
    exact e.symm_apply_apply (p t)
  · intro t
    refine (congrArg e.symm (H.map_one_left t)).trans ?_
    exact e.symm_apply_apply (q t)
  · intro t x hx
    refine (congrArg e.symm (H.prop' t x hx)).trans ?_
    exact e.symm_apply_apply (p x)

theorem actualBillerInput_quotient_simplyConnected {G:Type*} [Group G] [TopologicalSpace G]
    {n:ℕ} [MulAction G (RoundSphereType n)]
    (B:ActualBillerSphereInput G n) (hn:1<n):
    SimplyConnectedSpace (G ⧸ MulAction.stabilizer G B.x):=by
  letI:=sphereCoordinateSimplyConnected n (by omega)
  exact actualHomeomorph_simplyConnected B.quotientSphere

theorem actualBillerInput_no_nonsimplyConnected_exception {G:Type*} [Group G] [TopologicalSpace G]
    {n:ℕ} [MulAction G (RoundSphereType n)]
    (B:ActualBillerSphereInput G n) (hn:1<n)
    {P:Type*} [TopologicalSpace P] (hP:¬SimplyConnectedSpace P):
    ¬Nonempty ((G ⧸ MulAction.stabilizer G B.x)≃ₜP):=by
  rintro ⟨e⟩
  letI:=actualBillerInput_quotient_simplyConnected B hn
  exact hP (actualHomeomorph_simplyConnected e.symm)

end
end HomogeneousRanders
