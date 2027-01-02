import HomogeneousRanders.ActualSphereActionTwoQuaternionFactors

/-! If the two-quaternion product were homeomorphic to a sphere
of dimension >3, the actual lower-dimensional sphere nullhomotopy
would make the identity of S³ nullhomotopic by composing inclusion
with the homeomorphism and its inverse followed by projection.
The non-nullhomotopy of that identity is a separate classical
topological dependency, not an axiom inserted into the proof. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContinuousMap

theorem actualTwoQuat_homeomorph_highSphere_identityNull {n:ℕ} (hn:3<n)
    (E:ActualTwoQuat≃ₜRoundSphereType n):
    ∃ a:RoundSphereType 3,
      (ContinuousMap.id (RoundSphereType 3)).Homotopic (ContinuousMap.const (RoundSphereType 3) a):=by
  let i:=fun x:RoundSphereType 3=>(actualUnitQuaternionSphereHomeo.symm x,(1:ActualUnitQuaternion))
  have hi:Continuous i:=actualUnitQuaternionSphereHomeo.symm.continuous.prodMk continuous_const
  let f:C(RoundSphereType 3,RoundSphereType n):=⟨E∘i,E.continuous.comp hi⟩
  obtain ⟨q,⟨H⟩⟩:=actualSphere_lowerDimension_nullHomotopic hn f
  let r:=fun y:RoundSphereType n=>actualUnitQuaternionSphereHomeo (E.symm y).1
  have hr:Continuous r:=actualUnitQuaternionSphereHomeo.continuous.comp
    (continuous_fst.comp E.symm.continuous)
  refine ⟨r q,⟨{toFun:=fun z=>r (H z),continuous_toFun:=hr.comp H.continuous, map_zero_left:=?_,map_one_left:=?_}⟩⟩
  · intro x
    refine (congrArg r (H.map_zero_left x)).trans ?_
    change actualUnitQuaternionSphereHomeo (E.symm (E (i x))).1=x
    rw [E.symm_apply_apply]
    exact actualUnitQuaternionSphereHomeo.apply_symm_apply x
  · intro x
    exact congrArg r (H.map_one_left x)

theorem actualTwoQuat_highSphere_exclusion {n:ℕ} (hn:3<n)
    (hS3:∀ a:RoundSphereType 3,
      ¬(ContinuousMap.id (RoundSphereType 3)).Homotopic (ContinuousMap.const (RoundSphereType 3) a)):
    ¬Nonempty (ActualTwoQuat≃ₜRoundSphereType n):=by
  rintro ⟨E⟩
  obtain ⟨a,ha⟩:=actualTwoQuat_homeomorph_highSphere_identityNull hn E
  exact hS3 a ha

end
end HomogeneousRanders
