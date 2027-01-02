import HomogeneousRanders.ActualSphereActionSpin7

/-! Actual Spin(7) sphere transitivity follows by a two-plane
rotation from the real basis vector and the concrete octonion
elimination subgroup. Its actual stabilizer contains that subgroup,
which is transitive on imaginary unit vectors. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped Matrix BigOperators

theorem octAxis_dot (i:OIndex) (x:Vec OIndex):dot (octAxis i) x=x i:=by
  simp [dot,octAxis]

theorem octAxis_unit (i:OIndex):OnSphere (octAxis i):=by
  unfold OnSphere;rw [octAxis_dot];simp [octAxis]

theorem spin7Simple_real_axis (c s:ℝ):
    (spin7SimpleRotation 1 2 c s).mulVec (octAxis 0)=c • octAxis 0+s • octAxis 1:=by
  have hK:(spin7K 1 2).mulVec (octAxis 0)=octAxis 1:=by
    funext k
    have H : spin7KInt 1 2 k 0 = if k=1 then 1 else 0 := by fin_cases k <;> decide +kernel
    simp [Matrix.mulVec,dotProduct,octAxis,←spin7_K_cast,H]
  unfold spin7SimpleRotation
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,hK]

theorem spin7_actual_transitive_base (x:Vec OIndex) (hx:OnSphere x):
    ∃ A:Matrix OIndex OIndex ℝ,ActualSpin7Group A ∧ A.mulVec (octAxis 0)=x:=by
  let a:=x 0
  let p:=x-a • octAxis 0
  have hp0:p 0=0:=by simp [p,a,octAxis]
  have hXp:x=a • octAxis 0+p:=by unfold p;abel
  have hpp:dot p p=1-a^2:=by
    unfold p
    rw [dotSubLeft,dotSubRight,dotSubRight,dotSmulLeft,dotSmulRight,dotSmulLeft,dotSmulRight,
      dotSwapActual x (octAxis 0),octAxis_dot,octAxis_dot]
    change dot x x=1 at hx
    rw [hx];simp [octAxis,a];ring
  by_cases hpn:p=0
  · have ha:a^2=1:=by rw [hpn] at hpp;simp [dot] at hpp;linarith
    refine ⟨spin7SimpleRotation 1 2 a 0,ActualSpin7Group.rotation 1 2 (by decide) a 0 (by nlinarith),?_⟩
    rw [spin7Simple_real_axis,zero_smul,add_zero,hXp,hpn,add_zero]
  · let r:=roundLength p
    have hr:0<r:=roundLengthPositive p hpn
    have hr2:r^2=dot p p:=actualRoundLengthSquare p
    let u:=r⁻¹ • p
    have hu:OnSphere u:=by
      unfold OnSphere u
      rw [dotSmulLeft,dotSmulRight,←hr2]
      field_simp [hr.ne']
    have hu0:u 0=0:=by simp [u,hp0]
    obtain ⟨B,hB,hBG,hBu⟩:=oct_G2_to_first_axis u hu hu0
    have hBS:=octComp_in_Spin7 hBG
    have hP:r • u=p:=by unfold u;rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    have hBp:B.mulVec p=r • octAxis 1:=by rw [←hP,Matrix.mulVec_smul,hBu]
    have hBx:B.mulVec x=a • octAxis 0+r • octAxis 1:=by
      rw [hXp,Matrix.mulVec_add,Matrix.mulVec_smul,hB.2.1,hBp]
    let R:=spin7SimpleRotation 1 2 a r
    have hR:ActualSpin7Group R:=ActualSpin7Group.rotation 1 2 (by decide) a r (by nlinarith [hr2,hpp])
    refine ⟨B.transpose*R,ActualSpin7Group.mul (ActualSpin7Group.inverse hBS) hR,?_⟩
    rw [←Matrix.mulVec_mulVec,spin7Simple_real_axis,←hBx,octPairing_leftInverse hB.1]

theorem spin7_actual_stabilizer_real (x y:Vec OIndex) (hx:OnSphere x) (hy:OnSphere y)
    (hxt:Tangent (octAxis 0) x) (hyt:Tangent (octAxis 0) y):
    ∃ A:Matrix OIndex OIndex ℝ,ActualSpin7Group A ∧ A.mulVec (octAxis 0)=octAxis 0 ∧ A.mulVec x=y:=by
  have hx0:x 0=0:=by unfold Tangent at hxt;simpa [octAxis_dot] using hxt
  have hy0:y 0=0:=by unfold Tangent at hyt;simpa [octAxis_dot] using hyt
  obtain ⟨A,hA,hAG,hAx⟩:=oct_G2_imaginary_transitive x y hx hy hx0 hy0
  exact ⟨A,octComp_in_Spin7 hAG,hA.2.1,hAx⟩

theorem actualSpin7_round_isotropy:ActualRoundIsotropyAction ActualSpin7Group:=by
  refine ⟨fun A hA=>spin7Group_pairing hA,?_,?_⟩
  · intro x z hx hz
    obtain ⟨A,hA,hAx⟩:=spin7_actual_transitive_base x hx
    obtain ⟨B,hB,hBz⟩:=spin7_actual_transitive_base z hz
    exact ⟨B*A.transpose,ActualSpin7Group.mul hB (ActualSpin7Group.inverse hA),
      by rw [←Matrix.mulVec_mulVec,←hAx,octPairing_leftInverse (spin7Group_pairing hA),hBz]⟩
  · intro x y z hx hy hz hxy hxz
    obtain ⟨A,hA,hAx⟩:=spin7_actual_transitive_base x hx
    have hAp:=spin7Group_pairing hA
    have hAT:=spin7Group_pairing (ActualSpin7Group.inverse hA)
    let u:=A.transpose.mulVec y
    let v:=A.transpose.mulVec z
    have hu:OnSphere u:=by unfold OnSphere u;rw [hAT.2];exact hy
    have hv:OnSphere v:=by unfold OnSphere v;rw [hAT.2];exact hz
    have hru:Tangent (octAxis 0) u:=by unfold Tangent u;rw [←sphereMatrix_dot_transpose,hAx];exact hxy
    have hrv:Tangent (octAxis 0) v:=by unfold Tangent v;rw [←sphereMatrix_dot_transpose,hAx];exact hxz
    obtain ⟨B,hB,hB0,hBuv⟩:=spin7_actual_stabilizer_real u v hu hv hru hrv
    let C:=A*B*A.transpose
    refine ⟨C,ActualSpin7Group.mul (ActualSpin7Group.mul hA hB) (ActualSpin7Group.inverse hA),?_,?_⟩
    · unfold C;rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,←hAx,octPairing_leftInverse hAp,hB0]
    · unfold C;rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,show A.transpose.mulVec y=u from rfl,hBuv]
      unfold v;exact octPairing_rightInverse hAp z

end
end HomogeneousRanders
