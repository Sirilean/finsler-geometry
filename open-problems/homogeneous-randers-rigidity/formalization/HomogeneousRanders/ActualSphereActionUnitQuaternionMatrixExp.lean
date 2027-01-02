import HomogeneousRanders.ActualSphereActionUnitQuaternionBracket
import HomogeneousRanders.ActualSphereActionOrbitDifferentialKernel

/-! The actual Banach-algebra exponential of an imaginary
quaternion's left-regular matrix agrees with its explicit
quaternion sine-cosine exponential. Prove this by differentiating
the matrix product with the inverse exponential, not by assuming
that the exponential commutes with the representation. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology

theorem actualQuaternionVec_hasDerivAt (q:ℝ→Q4) (a:Q4) (t:ℝ)
    (h:HasQDerivAt q a t):
    HasDerivAt (fun s=>actualQuaternionVec (q s)) (actualQuaternionVec a) t:=by
  apply hasDerivAt_pi.2
  intro i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

theorem actualQuaternionLeft_exp (ξ:Q4) (hξ:Q4.Imaginary ξ) (t:ℝ):
    NormedSpace.exp ℝ (t • actualQuaternionLeft (actualQuaternionVec ξ))=
      actualQuaternionLeft (actualQuaternionVec (qExpImaginary ξ t)):=by
  let A:=actualQuaternionLeft (actualQuaternionVec ξ)
  let N:=fun s:ℝ=>actualQuaternionLeft (actualQuaternionVec (qExpImaginary ξ s))
  let M:=fun s:ℝ=>NormedSpace.exp ℝ (s • (-A))
  have hN:∀ s,HasDerivAt N (N s*A) s:=by
    intro s
    have hd:=actualQuaternionVec_hasDerivAt _ _ s (qExpImaginaryDerivative ξ hξ s)
    have he:=actualQuaternionLeftCoordinate.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hd
    change HasDerivAt N (actualQuaternionLeft (actualQuaternionVec (Q4.mul (qExpImaginary ξ s) ξ))) s at he
    rw [actualQuaternionLeft_mul] at he
    exact he
  have hM:∀ s,HasDerivAt M ((-A)*M s) s:=fun s=>hasDerivAt_exp_smul_const' (-A) s
  let c:=fun s:ℝ=>N s*M s
  have hc:∀ s,HasDerivAt c 0 s:=by
    intro s
    have h := (hN s).mul (hM s)
    rw [mul_assoc, neg_mul A (M s), mul_neg, add_neg_cancel] at h
    exact h
  have h0:c 0=1:=by
    simp [c,N,M,qExpImaginaryZero,actualQuaternionLeft_one,NormedSpace.exp_zero]
  have hc' : N t*M t=1:=(actualDerivativeZero_curve_constant c hc t).trans h0
  have hInv:M t*NormedSpace.exp ℝ (t • A)=1:=by
    unfold M
    rw [←NormedSpace.exp_add_of_commute (((Commute.refl A).neg_left.smul_left t).smul_right t)]
    simp [smul_neg,NormedSpace.exp_zero]
  calc
    NormedSpace.exp ℝ (t • A)=(N t*M t)*NormedSpace.exp ℝ (t • A):=by rw [hc',one_mul]
    _=N t*(M t*NormedSpace.exp ℝ (t • A)):=mul_assoc _ _ _
    _=N t:=by rw [hInv,mul_one]

theorem actualQuaternionExp_direction_groupValue (S:Subgroup ActualUnitQuaternion)
    [CompactSpace S] (v:actualMatrixGroupDirections (actualUnitQuaternionRestrictedEmbedding S)):
    let ξ:=actualVecQuaternion ((id (α := ActualQuatEnd) v.val) actualQuaternionIdentityVec)
    (actualMatrixGroupExp (actualUnitQuaternionRestrictedEmbedding S) v).val.value=
      qExpImaginary ξ 1:=by
  let ξ:=actualVecQuaternion ((id (α := ActualQuatEnd) v.val) actualQuaternionIdentityVec)
  have hi:Q4.Imaginary ξ:=actualUnitQuaternionDirection_imag S v
  have hv:v.val=actualQuaternionLeft (actualQuaternionVec ξ):=by
    rw [actualVecQuaternion_inverse]
    exact actualUnitQuaternionDirection_left S v
  let g:=actualMatrixGroupExp (actualUnitQuaternionRestrictedEmbedding S) v
  have he:actualQuaternionLeft (actualQuaternionVec g.val.value)=NormedSpace.exp ℝ v.val:=
    actualMatrixGroupExp_value _ v
  rw [hv,←one_smul ℝ (actualQuaternionLeft (actualQuaternionVec ξ)),
    actualQuaternionLeft_exp ξ hi 1] at he
  have h:=actualQuaternionLeft_injective he
  simpa only [actualQuaternionVec_inverse] using congrArg actualVecQuaternion h

end
end HomogeneousRanders
