import HomogeneousRanders.ActualSphereActionUnitQuaternionAxis
import HomogeneousRanders.ActualSphereActionSimplyConnectedCircleSubgroup

/-! The unit quaternion axis subgroup has a literal faithful
continuous unit-complex representation by its real coefficient
and axial imaginary coefficient. This turns the abstract
circle-loop obstruction into the actual SU2 stabilizer case. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology

def actualQuaternionAxisComplex (u:Vec (Fin 3)) (q:Q4):ℂ:=
  (q.r:ℂ)+(dot u (imagCoordinates q):ℂ)*Complex.I

theorem actualQuaternionAxisComplex_value (u:Vec (Fin 3)) (hu:dot u u=1) (a b:ℝ):
    actualQuaternionAxisComplex u (actualQuaternionAxisValue u a b)=(a:ℂ)+(b:ℂ)*Complex.I:=by
  have h:imagCoordinates (actualQuaternionAxisValue u a b)=b • u:=by
    funext i
    fin_cases i <;> simp [actualQuaternionAxisValue,Q4.realQ,Q4.add,Q4.scale,Q4.one,
      imagCoordinates,imag3,Pi.smul_apply,smul_eq_mul]
  have hr:(actualQuaternionAxisValue u a b).r=a:=by
    simp [actualQuaternionAxisValue,Q4.realQ,Q4.add,Q4.scale,Q4.one,imag3]
  rw [actualQuaternionAxisComplex,hr,h,dotSmulRight,hu,mul_one]

theorem actualQuaternionAxisComplex_norm (u:Vec (Fin 3)) (hu:dot u u=1)
    (q:ActualUnitQuaternion) (hq:q∈actualQuaternionAxisGroup u hu):
    ‖actualQuaternionAxisComplex u q.value‖=1:=by
  obtain ⟨a,b,h⟩:=hq
  have hU:q.value=actualQuaternionAxisValue u a b:=h
  have hab:a^2+b^2=1:=by
    rw [←actualQuaternionAxisValue_norm u hu,←hU]
    exact q.unit
  rw [hU,actualQuaternionAxisComplex_value u hu]
  have hs:Complex.normSq ((a:ℂ)+(b:ℂ)*Complex.I)=1:=by
    simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    nlinarith
  rw [Complex.normSq_eq_norm_sq] at hs
  nlinarith [norm_nonneg ((a:ℂ)+(b:ℂ)*Complex.I)]

theorem actualQuaternionAxisComplex_injective_on (u:Vec (Fin 3)) (hu:dot u u=1)
    {p q:ActualUnitQuaternion}
    (hp:p∈actualQuaternionAxisGroup u hu) (hq:q∈actualQuaternionAxisGroup u hu)
    (h:actualQuaternionAxisComplex u p.value=actualQuaternionAxisComplex u q.value):p=q:=by
  obtain ⟨a,b,ha⟩:=hp
  obtain ⟨c,d,hc⟩:=hq
  rw [ha,hc,actualQuaternionAxisComplex_value u hu,actualQuaternionAxisComplex_value u hu] at h
  have hac:a=c:=by simpa [Complex.mul_re] using congrArg Complex.re h
  have hbd:b=d:=by simpa [Complex.mul_im] using congrArg Complex.im h
  exact actualUnitQuaternion_ext (by rw [ha,hc,hac,hbd])

theorem actualQuaternionAxisComplex_mul (u:Vec (Fin 3)) (hu:dot u u=1)
    {p q:ActualUnitQuaternion} (hp:p∈actualQuaternionAxisGroup u hu)
    (hq:q∈actualQuaternionAxisGroup u hu):
    actualQuaternionAxisComplex u (p*q).value=
      actualQuaternionAxisComplex u p.value*actualQuaternionAxisComplex u q.value:=by
  obtain ⟨a,b,ha⟩:=hp
  obtain ⟨c,d,hc⟩:=hq
  change actualQuaternionAxisComplex u (Q4.mul p.value q.value)=_
  rw [ha,hc,actualQuaternionAxisValue_mul u hu,actualQuaternionAxisComplex_value u hu,
    actualQuaternionAxisComplex_value u hu,actualQuaternionAxisComplex_value u hu]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

theorem actualQuaternionAxisComplex_continuous (u:Vec (Fin 3)):
    Continuous (fun q:ActualUnitQuaternion=>actualQuaternionAxisComplex u q.value):=by
  have he:(fun q:ActualUnitQuaternion=>actualQuaternionAxisComplex u q.value)=
      (fun v:Vec (Fin 4)=>(v 0:ℂ)+(dot u (stereoTail v):ℂ)*Complex.I)∘actualUnitQuaternionVec:=by
    funext q
    have ht : imagCoordinates q.value = stereoTail (actualUnitQuaternionVec q) := by
      funext i; fin_cases i <;> rfl
    unfold actualQuaternionAxisComplex
    rw [ht]
    rfl
  rw [he]
  apply Continuous.comp _ actualUnitQuaternionVec_continuous
  unfold dot stereoTail
  fun_prop

def actualQuaternionAxisRepresentation (S:Subgroup ActualUnitQuaternion)
    (u:Vec (Fin 3)) (hu:dot u u=1) (hS:S≤actualQuaternionAxisGroup u hu):S→*ℂˣ where
  toFun q:=Units.mk0 (actualQuaternionAxisComplex u q.val.value) (by
    intro h
    have hn:=actualQuaternionAxisComplex_norm u hu q.val (hS q.property)
    rw [h,norm_zero] at hn
    norm_num at hn)
  map_one':=by
    apply Units.ext
    change actualQuaternionAxisComplex u Q4.one=1
    simp [actualQuaternionAxisComplex,Q4.one,imagCoordinates,dot]
  map_mul' p q:=Units.ext (actualQuaternionAxisComplex_mul u hu (hS p.property) (hS q.property))

theorem actualQuaternionAxisRepresentation_continuousVal
    (S:Subgroup ActualUnitQuaternion) (u:Vec (Fin 3)) (hu:dot u u=1)
    (hS:S≤actualQuaternionAxisGroup u hu):
    Continuous (fun g:S=>(actualQuaternionAxisRepresentation S u hu hS g).val):=
  (actualQuaternionAxisComplex_continuous u).comp continuous_subtype_val

theorem actualQuaternionAxisRepresentation_injective
    (S:Subgroup ActualUnitQuaternion) (u:Vec (Fin 3)) (hu:dot u u=1)
    (hS:S≤actualQuaternionAxisGroup u hu):Function.Injective (actualQuaternionAxisRepresentation S u hu hS):=by
  intro p q h
  exact Subtype.ext (actualQuaternionAxisComplex_injective_on u hu (hS p.property) (hS q.property)
    (congrArg Units.val h))

theorem actualQuaternionAxisSubgroup_simplyConnected_trivial
    (S:Subgroup ActualUnitQuaternion) [CompactSpace S] [SimplyConnectedSpace S]
    (u:Vec (Fin 3)) (hu:dot u u=1) (hS:S≤actualQuaternionAxisGroup u hu):S=⊥:=by
  have h:=actualCompactSimplyConnectedCircleSubgroup_trivial (actualQuaternionAxisRepresentation S u hu hS)
    (actualQuaternionAxisRepresentation_continuousVal S u hu hS)
    (actualQuaternionAxisRepresentation_injective S u hu hS)
    (fun q=>actualQuaternionAxisComplex_norm u hu q.val (hS q.property))
  apply le_antisymm _ bot_le
  intro q hq
  exact Subgroup.mem_bot.mpr (congrArg Subtype.val (h ⟨q,hq⟩))

end
end HomogeneousRanders
