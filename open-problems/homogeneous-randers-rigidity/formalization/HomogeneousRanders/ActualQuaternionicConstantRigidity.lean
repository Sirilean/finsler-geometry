import HomogeneousRanders.ActualGeodesicCoordinateReindex
import HomogeneousRanders.ActualSU2CommonEndpointRigidity
import HomogeneousRanders.ActualQuaternionicHigherRank

/-! The original constant flag curvature quaternionic theorem:
the dimension-three SU2 argument now receives its actual common
endpoint/no-return theorem, rather than an extra premise. The
higher quaternionic ranks use the original mixed-momentum proof.
The finite coordinate equivalence retains every original
geodesic predicate and endpoint. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set

theorem actualConstantFirstTimeAnyIndex {ι : Type*} [Fintype ι] {n : ℕ}
    (hn : 1<n) (e : ι≃Fin (n+1)) (F : SphereMetric ι)
    (hK : ConstantFlag n F 1) (x : Vec ι) (hx : OnSphere x) :
    ∃ z : Vec ι,OnSphere z ∧ z≠x ∧
      ∀ γ,UnitGeodesic n F γ→γ 0=x→
        FirstConjugateAt n F γ Real.pi ∧ γ Real.pi=z ∧
        ∀ t,0<t→t≤Real.pi→γ t≠x := by
  let A := actualVecReindex e
  let G := actualReindexedMetric F e
  have hG := actualReindexConstantFlag F e 1 hK
  have hxA : OnSphere (A x) := by unfold OnSphere;rw [actualVecReindexDot];exact hx
  obtain ⟨z,hz,hzn,hEnd⟩ := actualConstantFirstTimeGoal n hn G hG (A x) hxA
  refine ⟨A.symm z,?_,?_,?_⟩
  · have h := actualVecReindexDot e (A.symm z) (A.symm z)
    rw [A.apply_symm_apply] at h
    exact h.symm.trans hz
  · intro h
    exact hzn (by simpa using congrArg A h)
  · intro γ hγ hγ0
    have hγ' := actualReindexUnitGeodesic F e γ hγ
    have h0 : (A ∘ γ) 0=A x := by simp [hγ0]
    obtain ⟨hFirst,he,hnr⟩ := hEnd (A ∘ γ) hγ' h0
    refine ⟨(actualReindexFirstConjugateIff F e γ hγ _).mpr hFirst,
      A.injective (by simpa using he),?_⟩
    intro t ht htπ h
    exact hnr t ht htπ (congrArg A h)

theorem actualSU2ConstantRigidity (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hK : ConstantFlag 3 F 1) : QuaternionicConclusion F := by
  let e : QIndex 1≃Fin (3+1) := Fintype.equivFinOfCardEq (by simp [QIndex])
  let x := baseX (by decide : 1≤1)
  have hx : OnSphere x := quaternionicBaseXUnit _
  obtain ⟨z,hz,hzn,hEnd⟩ := actualConstantFirstTimeAnyIndex (by decide : 1<3) e F hK x hx
  have hN : NormalizedScalar F := ⟨constantFlagToScalar F 1 hK,
    fun γ hγ=>actualConstantFirstConjugatePi (by decide : 2≤3) F hK γ hγ⟩
  exact actualSU2RigidityFromNormalizedCommonEndpoint F hF hN z
    (fun γ hγ h0=>(hEnd γ hγ h0).2)

theorem actualQuaternionicConstantRigidity : QuaternionicRigidityGoal := by
  intro k hk F hF hK
  rcases eq_or_lt_of_le hk with he|hlt
  · subst k
    exact actualSU2ConstantRigidity F hF (by simpa using hK)
  · exact actualQuaternionicHigherRankRigidity (by omega) F hF hK

end
end HomogeneousRanders
