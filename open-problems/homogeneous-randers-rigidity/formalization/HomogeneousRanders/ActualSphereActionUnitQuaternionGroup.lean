import HomogeneousRanders.ActualSphereActionSU2Subalgebra
import HomogeneousRanders.ActualSphereActionStabilizerConnectivity
import HomogeneousRanders.ActualQuaternionExponential

/-! The actual unit quaternion group on the four real-coordinate
sphere. The Lie group construction uses its literal multiplication
and inverse, and its simply connected topology is transported
from the already proved S³ result. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology

def actualQuaternionVec (q:Q4):Vec (Fin 4):=![q.r,q.i,q.j,q.k]
def actualVecQuaternion (v:Vec (Fin 4)):Q4:=⟨v 0,v 1,v 2,v 3⟩

theorem actualQuaternionVec_inverse (q:Q4):actualVecQuaternion (actualQuaternionVec q)=q:=by
  apply Q4.extCoordinates <;> rfl

theorem actualVecQuaternion_inverse (v:Vec (Fin 4)):actualQuaternionVec (actualVecQuaternion v)=v:=by
  funext i
  fin_cases i <;> rfl

theorem actualQuaternionVec_norm (q:Q4):dot (actualQuaternionVec q) (actualQuaternionVec q)=Q4.sqNorm q:=by
  simp [actualQuaternionVec,dot,Fin.sum_univ_succ,Q4.sqNorm,Q4.ip,add_assoc]

structure ActualUnitQuaternion where
  value:Q4
  unit:Q4.sqNorm value=1

def actualUnitQuaternionVec (q:ActualUnitQuaternion):Vec (Fin 4):=actualQuaternionVec q.value

theorem actualUnitQuaternion_ext {p q:ActualUnitQuaternion} (h:p.value=q.value):p=q:=by
  cases p
  cases q
  simp_all

instance actualUnitQuaternionGroup:Group ActualUnitQuaternion where
  one:=⟨Q4.one,by simp [Q4.one,Q4.sqNorm,Q4.ip]⟩
  mul p q:=⟨Q4.mul p.value q.value,by rw [Q4.sqNormMul,p.unit,q.unit,mul_one]⟩
  inv p:=⟨Q4.conj p.value,by rw [Q4.sqNormConj,p.unit]⟩
  mul_assoc p q r:=actualUnitQuaternion_ext (Q4.mulAssoc _ _ _)
  one_mul p:=actualUnitQuaternion_ext (Q4.oneMul _)
  mul_one p:=actualUnitQuaternion_ext (Q4.mulOne _)
  inv_mul_cancel p:=actualUnitQuaternion_ext (by
    change Q4.mul (Q4.conj p.value) p.value=Q4.one
    rw [Q4.conjMulSelf,p.unit]
    apply Q4.extCoordinates <;> simp [Q4.scale,Q4.one])

instance actualUnitQuaternionTopology:TopologicalSpace ActualUnitQuaternion:=
  TopologicalSpace.induced actualUnitQuaternionVec inferInstance

theorem actualUnitQuaternionVec_continuous:Continuous actualUnitQuaternionVec:=continuous_induced_dom

def actualUnitQuaternionSphereHomeo:ActualUnitQuaternion≃ₜRoundSphereType 3 where
  toFun p:=⟨actualUnitQuaternionVec p,(actualQuaternionVec_norm p.value).trans p.unit⟩
  invFun x:=⟨actualVecQuaternion x.val,by
    rw [←actualQuaternionVec_norm,actualVecQuaternion_inverse]
    exact x.property⟩
  left_inv p:=actualUnitQuaternion_ext (actualQuaternionVec_inverse p.value)
  right_inv x:=Subtype.ext (actualVecQuaternion_inverse x.val)
  continuous_toFun:=actualUnitQuaternionVec_continuous.subtype_mk _
  continuous_invFun:=continuous_induced_rng.mpr (by
    have he:(fun x:RoundSphereType 3=>actualQuaternionVec (actualVecQuaternion x.val))=Subtype.val:=
      funext (fun x=>actualVecQuaternion_inverse x.val)
    change Continuous (fun x:RoundSphereType 3=>actualQuaternionVec (actualVecQuaternion x.val))
    rw [he]
    exact continuous_subtype_val)

instance actualUnitQuaternionCompact:CompactSpace ActualUnitQuaternion:=
  by
    letI : CompactSpace (RoundSphereType 3) := actualCoordinateSphereCompactSpace 3
    apply isCompact_univ_iff.mp
    simpa only [Set.image_univ,actualUnitQuaternionSphereHomeo.symm.surjective.range_eq] using (isCompact_univ.image actualUnitQuaternionSphereHomeo.symm.continuous)

instance actualUnitQuaternionSimplyConnected:SimplyConnectedSpace ActualUnitQuaternion:=by
  letI:=sphereCoordinateSimplyConnected 3 (by norm_num)
  exact actualHomeomorph_simplyConnected actualUnitQuaternionSphereHomeo

theorem actualUnitQuaternion_mulVec (p q:ActualUnitQuaternion):
    actualUnitQuaternionVec (p*q)=actualQuaternionVec (Q4.mul (actualVecQuaternion (actualUnitQuaternionVec p))
      (actualVecQuaternion (actualUnitQuaternionVec q))) :=by
  simp only [actualUnitQuaternionVec,actualQuaternionVec_inverse]
  rfl

instance actualUnitQuaternionTopologicalGroup:IsTopologicalGroup ActualUnitQuaternion where
  continuous_mul:=continuous_induced_rng.mpr (by
    have he:(fun p:ActualUnitQuaternion×ActualUnitQuaternion=>actualUnitQuaternionVec (p.1*p.2))=
      (fun p=>actualQuaternionVec (Q4.mul (actualVecQuaternion p.1) (actualVecQuaternion p.2))) ∘
        (fun p=>(actualUnitQuaternionVec p.1,actualUnitQuaternionVec p.2)):=by
      funext p;exact actualUnitQuaternion_mulVec p.1 p.2
    change Continuous (fun p:ActualUnitQuaternion×ActualUnitQuaternion=>actualUnitQuaternionVec (p.1*p.2))
    rw [he]
    apply Continuous.comp _ ((actualUnitQuaternionVec_continuous.comp continuous_fst).prodMk
      (actualUnitQuaternionVec_continuous.comp continuous_snd))
    unfold actualQuaternionVec actualVecQuaternion Q4.mul
    apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop)
  continuous_inv:=continuous_induced_rng.mpr (by
    have he:(fun p:ActualUnitQuaternion=>actualUnitQuaternionVec p⁻¹)=
      (fun v=>actualQuaternionVec (Q4.conj (actualVecQuaternion v)))∘actualUnitQuaternionVec:=by
      funext p
      simp only [Function.comp_apply,actualUnitQuaternionVec,actualQuaternionVec_inverse]
      rfl
    change Continuous (fun p:ActualUnitQuaternion=>actualUnitQuaternionVec p⁻¹)
    rw [he]
    apply Continuous.comp _ actualUnitQuaternionVec_continuous
    unfold actualQuaternionVec actualVecQuaternion Q4.conj
    apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop)

end
end HomogeneousRanders
