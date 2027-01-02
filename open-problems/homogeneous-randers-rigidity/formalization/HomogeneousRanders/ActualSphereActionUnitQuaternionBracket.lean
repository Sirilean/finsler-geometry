import HomogeneousRanders.ActualSphereActionUnitQuaternionDirections

/-! The actual closed-subgroup direction image under imaginary
quaternion coordinates is closed under cross product, since the
real matrix commutator is twice the quaternion cross product. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology

variable (S:Subgroup ActualUnitQuaternion) [CompactSpace S]

theorem actualUnitQuaternionDirectionIm_crossClosed:
    ∀ u∈(LinearMap.range (actualUnitQuaternionDirectionIm S)),∀ v∈(LinearMap.range (actualUnitQuaternionDirectionIm S)),
      su2BodyCross u v∈(LinearMap.range (actualUnitQuaternionDirectionIm S)):=by
  rintro u ⟨a,rfl⟩ v ⟨b,rfl⟩
  let D:=actualUnitQuaternionRestrictedEmbedding S
  let c:actualMatrixGroupDirections D:=(1/2:ℝ) • actualMatrixGroupBracket D a b
  refine ⟨c,?_⟩
  let u:=id (α := ActualQuatEnd) a.val actualQuaternionIdentityVec
  let v:=id (α := ActualQuatEnd) b.val actualQuaternionIdentityVec
  have ha:a.val=actualQuaternionLeft u:=actualUnitQuaternionDirection_left S a
  have hb:b.val=actualQuaternionLeft v:=actualUnitQuaternionDirection_left S b
  have he:actualQuaternionLeft u*actualQuaternionLeft v=
      actualQuaternionLeft (actualQuaternionVec (Q4.mul (actualVecQuaternion u) (actualVecQuaternion v))):=by
    rw [actualQuaternionLeft_mul,actualVecQuaternion_inverse,actualVecQuaternion_inverse]
  have hf:actualQuaternionLeft v*actualQuaternionLeft u=
      actualQuaternionLeft (actualQuaternionVec (Q4.mul (actualVecQuaternion v) (actualVecQuaternion u))):=by
    rw [actualQuaternionLeft_mul,actualVecQuaternion_inverse,actualVecQuaternion_inverse]
  change stereoTail ((id (α := ActualQuatEnd) ((1/2:ℝ) • (a.val*b.val-b.val*a.val))) actualQuaternionIdentityVec)=
    su2BodyCross (stereoTail u) (stereoTail v)
  rw [ha,hb]
  change stereoTail (((1/2:ℝ) • (actualQuaternionLeft u*actualQuaternionLeft v-actualQuaternionLeft v*actualQuaternionLeft u)) actualQuaternionIdentityVec)=_
  rw [he,hf]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,actualQuaternionLeft_eval_one]
  funext i
  fin_cases i <;>
    simp [stereoTail,su2BodyCross,imagCoordinates,imag3,actualQuaternionVec,actualVecQuaternion,Q4.mul,
      Q4.cross,Pi.smul_apply,smul_eq_mul] <;> ring

theorem actualUnitQuaternionDirectionIm_classify:
    (LinearMap.range (actualUnitQuaternionDirectionIm S))=⊥ ∨
      (∃ u:Vec (Fin 3),u≠0∧(LinearMap.range (actualUnitQuaternionDirectionIm S))=Submodule.span ℝ {u}) ∨
      (LinearMap.range (actualUnitQuaternionDirectionIm S))=⊤:=
  actualSU2CrossSubspace_classify _ (actualUnitQuaternionDirectionIm_crossClosed S)

end
end HomogeneousRanders
