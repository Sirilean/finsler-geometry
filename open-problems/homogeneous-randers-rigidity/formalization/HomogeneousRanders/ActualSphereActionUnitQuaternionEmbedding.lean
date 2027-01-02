import HomogeneousRanders.ActualSphereActionUnitQuaternionGroup

/-! Concrete faithful real left-regular representation of the
actual unit quaternion group, in continuous linear endomorphisms
of ℝ⁴. The map is linear in the quaternion entries, so continuity
and all product identities are exact coordinate calculations. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology

def actualQuaternionLeftLinear (a:Vec (Fin 4)):Vec (Fin 4)→ₗ[ℝ]Vec (Fin 4) where
  toFun v:=actualQuaternionVec (Q4.mul (actualVecQuaternion a) (actualVecQuaternion v))
  map_add' u v:=by
    funext i
    fin_cases i <;> simp [actualQuaternionVec,actualVecQuaternion,Q4.mul,Pi.add_apply] <;> ring
  map_smul' t v:=by
    funext i
    fin_cases i <;> simp [actualQuaternionVec,actualVecQuaternion,Q4.mul,Pi.smul_apply,smul_eq_mul] <;> ring

abbrev ActualQuatEnd:=Vec (Fin 4)→L[ℝ]Vec (Fin 4)

def actualQuaternionLeft (a:Vec (Fin 4)):ActualQuatEnd:=(actualQuaternionLeftLinear a).toContinuousLinearMap

theorem actualQuaternionLeft_apply (a v:Vec (Fin 4)):
    actualQuaternionLeft a v=actualQuaternionVec (Q4.mul (actualVecQuaternion a) (actualVecQuaternion v)):=rfl

def actualQuaternionLeftCoordinate:Vec (Fin 4)→ₗ[ℝ]ActualQuatEnd where
  toFun:=actualQuaternionLeft
  map_add' a b:=by
    ext v i
    fin_cases i <;> simp [actualQuaternionLeft_apply,actualQuaternionVec,actualVecQuaternion,Q4.mul,Pi.add_apply] <;> ring
  map_smul' t a:=by
    ext v i
    fin_cases i <;> simp [actualQuaternionLeft_apply,actualQuaternionVec,actualVecQuaternion,Q4.mul,Pi.smul_apply,smul_eq_mul] <;> ring

theorem actualQuaternionLeft_continuous:Continuous actualQuaternionLeft:=
  actualQuaternionLeftCoordinate.toContinuousLinearMap.continuous

theorem actualQuaternionLeft_mul (a b:Q4):
    actualQuaternionLeft (actualQuaternionVec (Q4.mul a b))=
      actualQuaternionLeft (actualQuaternionVec a)*actualQuaternionLeft (actualQuaternionVec b):=by
  ext v i
  change actualQuaternionLeft (actualQuaternionVec (Q4.mul a b)) v i=
    actualQuaternionLeft (actualQuaternionVec a) (actualQuaternionLeft (actualQuaternionVec b) v) i
  simp only [actualQuaternionLeft_apply,actualQuaternionVec_inverse,Q4.mulAssoc]

theorem actualQuaternionLeft_one:actualQuaternionLeft (actualQuaternionVec Q4.one)=1:=by
  ext v i
  change actualQuaternionLeft (actualQuaternionVec Q4.one) v i=v i
  rw [actualQuaternionLeft_apply,actualQuaternionVec_inverse,Q4.oneMul,actualVecQuaternion_inverse]

theorem actualQuaternionLeft_eval_one (a:Vec (Fin 4)):
    actualQuaternionLeft a (actualQuaternionVec Q4.one)=a:=by
  rw [actualQuaternionLeft_apply,actualQuaternionVec_inverse,Q4.mulOne,actualVecQuaternion_inverse]

theorem actualQuaternionLeft_injective:Function.Injective actualQuaternionLeft:=by
  intro a b h
  have he:=congrArg (fun L:ActualQuatEnd=>L (actualQuaternionVec Q4.one)) h
  simpa only [actualQuaternionLeft_eval_one] using he

def actualUnitQuaternionRepresentation:ActualUnitQuaternion→*ActualQuatEndˣ where
  toFun q:=
    {val:=actualQuaternionLeft (actualUnitQuaternionVec q)
     inv:=actualQuaternionLeft (actualUnitQuaternionVec q⁻¹)
     val_inv:=by
       refine (actualQuaternionLeft_mul (q).value (q⁻¹).value).symm.trans ?_
       change actualQuaternionLeft (actualUnitQuaternionVec (q*q⁻¹))=1
       rw [mul_inv_cancel]
       exact actualQuaternionLeft_one
     inv_val:=by
       refine (actualQuaternionLeft_mul (q⁻¹).value (q).value).symm.trans ?_
       change actualQuaternionLeft (actualUnitQuaternionVec (q⁻¹*q))=1
       rw [inv_mul_cancel]
       exact actualQuaternionLeft_one}
  map_one':=Units.ext actualQuaternionLeft_one
  map_mul' p q:=Units.ext (actualQuaternionLeft_mul p.value q.value)

theorem actualUnitQuaternionRepresentation_continuous:Continuous actualUnitQuaternionRepresentation:=by
  apply Units.continuous_iff.mpr
  exact ⟨actualQuaternionLeft_continuous.comp actualUnitQuaternionVec_continuous,
    actualQuaternionLeft_continuous.comp (actualUnitQuaternionVec_continuous.comp continuous_inv)⟩

theorem actualUnitQuaternionRepresentation_injective:Function.Injective actualUnitQuaternionRepresentation:=by
  intro p q h
  have he:=actualQuaternionLeft_injective (congrArg Units.val h)
  exact actualUnitQuaternion_ext (by
    simpa only [actualUnitQuaternionVec,actualQuaternionVec_inverse] using congrArg actualVecQuaternion he)

def actualUnitQuaternionEmbedding:ActualFiniteMatrixEmbedding ActualUnitQuaternion where
  A:=ActualQuatEnd
  φ:=actualUnitQuaternionRepresentation
  continuousφ:=actualUnitQuaternionRepresentation_continuous
  injectiveφ:=actualUnitQuaternionRepresentation_injective

end
end HomogeneousRanders
