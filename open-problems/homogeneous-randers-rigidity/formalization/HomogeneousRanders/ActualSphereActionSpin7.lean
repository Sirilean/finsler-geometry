import HomogeneousRanders.ActualSphereActionG2

/-! Standard Spin(7) spin representation via real Clifford generators.
The compensated octonion rotations are actual products of two
simple Spin(7) bivector rotations. Their membership is verified
by fixed exact integer matrix identities and a half-angle factor. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped Matrix BigOperators

def spin7J (i:Fin 7):Matrix OIndex OIndex ℝ:=fun r s=>(spin9JInt i r s:ℝ)

def spin7KInt (i j:Fin 7):Matrix OIndex OIndex ℤ:=spin9JInt i*spin9JInt j

def spin7K (i j:Fin 7):Matrix OIndex OIndex ℝ:=spin7J i*spin7J j

set_option maxRecDepth 100000 in
theorem spin7_K_int_skew (i j:Fin 7) (h:i≠j):
    (spin7KInt i j).transpose= -spin7KInt i j:=by
  have H:∀ i j:Fin 7,i≠j→(spin7KInt i j).transpose= -spin7KInt i j:=by intro a; fin_cases a <;> decide +kernel
  exact H i j h

set_option maxRecDepth 100000 in
theorem spin7_K_int_square (i j:Fin 7) (h:i≠j):
    spin7KInt i j*spin7KInt i j= -(1:Matrix OIndex OIndex ℤ):=by
  let m := fun a b : Fin 7 => fun y : OIndex => spin9JPerm a (spin9JPerm b y)
  let w := fun a b : Fin 7 => fun y : OIndex => spin9JSign a (spin9JPerm b y)*spin9JSign b y
  have E (x y : OIndex) : spin7KInt i j x y = if x=m i j y then w i j y else 0 := by
    unfold spin7KInt
    rw [Matrix.mul_apply,Finset.sum_eq_single (spin9JPerm j y)]
    · simp [spin9JInt,m,w,ite_mul]
    · intro u _ hu
      simp [spin9JInt,hu]
    · simp
  have H : ∀ a b : Fin 7,a≠b → ∀ y : OIndex,
      m a b (m a b y)=y ∧ w a b (m a b y)*w a b y= -1 := by
    unfold m w
    intro a
    fin_cases a <;> decide +kernel
  ext x y
  rw [Matrix.mul_apply,Finset.sum_eq_single (m i j y)]
  · obtain ⟨hm,hw⟩ := H i j h y
    rw [E,E,hm,if_pos rfl,Matrix.neg_apply,Matrix.one_apply]
    split_ifs with he
    · exact hw
    · simp
  · intro u _ hu;rw [E u y,if_neg hu,mul_zero]
  · simp


theorem spin7_K_cast (i j:Fin 7) (r s:OIndex):(spin7KInt i j r s:ℝ)=spin7K i j r s:=by
  unfold spin7KInt spin7K spin7J
  simp [Matrix.mul_apply]

theorem spin7_K_skew (i j:Fin 7) (h:i≠j):(spin7K i j).transpose= -spin7K i j:=by
  ext r s
  have H:=congrArg (fun A:Matrix OIndex OIndex ℤ=>(A r s:ℝ)) (spin7_K_int_skew i j h)
  simpa [spin7_K_cast] using H

theorem spin7_K_square (i j:Fin 7) (h:i≠j):spin7K i j*spin7K i j= -(1:Matrix OIndex OIndex ℝ):=by
  ext r s
  have H:=congrArg (fun A:Matrix OIndex OIndex ℤ=>(A r s:ℝ)) (spin7_K_int_square i j h)
  simp only [Matrix.mul_apply,Int.cast_sum,Int.cast_mul,Matrix.neg_apply,Int.cast_neg] at H
  simpa [spin7_K_cast,Matrix.mul_apply,Matrix.one_apply] using H

def spin7SimpleRotation (i j:Fin 7) (c s:ℝ):Matrix OIndex OIndex ℝ:=c • 1+s • spin7K i j

inductive ActualSpin7Group : Matrix OIndex OIndex ℝ→Prop
  | one:ActualSpin7Group 1
  | rotation (i j:Fin 7) (hij:i≠j) (c s:ℝ) (h:c^2+s^2=1):ActualSpin7Group (spin7SimpleRotation i j c s)
  | mul {A B}:ActualSpin7Group A→ActualSpin7Group B→ActualSpin7Group (A*B)
  | inverse {A}:ActualSpin7Group A→ActualSpin7Group A.transpose

theorem spin7Simple_orthogonal (i j:Fin 7) (hij:i≠j) (c s:ℝ) (h:c^2+s^2=1):
    (spin7SimpleRotation i j c s).transpose*(spin7SimpleRotation i j c s)=1 ∧
    (spin7SimpleRotation i j c s)*(spin7SimpleRotation i j c s).transpose=1:=by
  have hs:=spin7_K_skew i j hij
  have hsq:=spin7_K_square i j hij
  unfold spin7SimpleRotation
  rw [Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_one,Matrix.transpose_smul,hs]
  constructor <;> simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
    Matrix.neg_mul,Matrix.mul_neg,hsq,neg_neg,smul_neg,smul_smul] <;>
    rw [show c*c=c^2 by ring,show s*s=s^2 by ring] <;>
    ext r t <;> simp [Matrix.smul_apply,Matrix.add_apply,Matrix.neg_apply,Matrix.one_apply] <;> split <;> nlinarith [h]

theorem spin7Group_pairing {A:Matrix OIndex OIndex ℝ} (hA:ActualSpin7Group A):RealPairingMatrix A:=by
  induction hA with
  | one=>exact realPairingMatrix_one
  | rotation i j hij c s h=>
      obtain ⟨hL,hR⟩:=spin7Simple_orthogonal i j hij c s h
      constructor
      · intro y;exact ⟨(spin7SimpleRotation i j c s).transpose.mulVec y,by rw [Matrix.mulVec_mulVec,hR,Matrix.one_mulVec]⟩
      · intro x y;rw [sphereMatrix_dot_transpose,Matrix.mulVec_mulVec,hL,Matrix.one_mulVec]
  | mul _ _ hA hB=>exact realPairingMatrix_mul hA hB
  | @inverse A _ hA=>
      refine ⟨fun y=>⟨A.mulVec y,octPairing_leftInverse hA y⟩,?_⟩
      intro x y
      rw [←hA.2,octPairing_rightInverse hA,octPairing_rightInverse hA]

def spin7OctPairs:Fin 10→Fin 4→Fin 7:=
  ![![0,1,3,6],![0,3,2,5],![0,2,4,6],![0,5,2,3],![0,4,1,5],![0,6,1,3],
    ![1,2,3,4],![3,4,5,6],![1,4,2,3],![1,6,2,5]]

def spin7OctSigns:Fin 10→ℤ:=![-1,-1,1,1,-1,-1,-1,1,-1,1]

def spin7OctA (r:Fin 10):Matrix OIndex OIndex ℤ:=spin7KInt (spin7OctPairs r 0) (spin7OctPairs r 1)
def spin7OctB (r:Fin 10):Matrix OIndex OIndex ℤ:=spin7OctSigns r • spin7KInt (spin7OctPairs r 2) (spin7OctPairs r 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem spin7Oct_integer_identities:
    ∀ r:Fin 10,spin7OctA r+spin7OctB r=2 • octPlaneK r ∧
      spin7OctA r*spin7OctB r=1-2 • octPlaneP r ∧
      spin7OctSigns r^2=1 ∧
      spin7OctPairs r 0≠spin7OctPairs r 1 ∧ spin7OctPairs r 2≠spin7OctPairs r 3:=by
  intro r
  fin_cases r <;> decide +kernel

theorem spin7_unit_half_angle (c s:ℝ) (h:c^2+s^2=1):
    ∃ u v:ℝ,u^2+v^2=1 ∧ u^2-v^2=c ∧ 2*u*v=s:=by
  by_cases hc:c= -1
  · have hs:s=0:=by nlinarith
    exact ⟨0,1,by norm_num,by norm_num [hc],by norm_num [hs]⟩
  have hc1:-1<c:=lt_of_le_of_ne (by nlinarith [sq_nonneg s]) (Ne.symm hc)
  let u:=Real.sqrt ((1+c)/2)
  have hu:0<u:=Real.sqrt_pos.2 (by linarith)
  have hu2:u^2=(1+c)/2:=Real.sq_sqrt (by linarith)
  let v:=s/(2*u)
  have huv:2*u*v=s:=by unfold v;field_simp [hu.ne']
  have hv2:v^2=(1-c)/2:=by
    unfold v
    field_simp [hu.ne']
    nlinarith [h,hu2]
  exact ⟨u,v,by linarith,by linarith,huv⟩

theorem spin7CompRotation (r:Fin 10) (c s:ℝ) (h:c^2+s^2=1):ActualSpin7Group (octRotation r c s):=by
  obtain ⟨u,v,hu,hc,hs⟩:=spin7_unit_half_angle c s h
  obtain ⟨hA,hAB,hσ,hi,hj⟩:=spin7Oct_integer_identities r
  let i:=spin7OctPairs r 0
  let j:=spin7OctPairs r 1
  let k:=spin7OctPairs r 2
  let l:=spin7OctPairs r 3
  let σ:ℝ:=spin7OctSigns r
  have hSigma:σ^2=1:=by unfold σ; exact_mod_cast hσ
  have hV:u^2+(σ*v)^2=1:=by rw [mul_pow,hSigma,one_mul];exact hu
  have hA':∀ a b:OIndex,spin7K i j a b+σ*spin7K k l a b=2*(octPlaneK r a b:ℝ):=by
    intro a b
    have H:=congrArg (fun M:Matrix OIndex OIndex ℤ=>(M a b:ℝ)) hA
    simp only [spin7OctA,spin7OctB,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,two_smul,Int.cast_add,Int.cast_mul,spin7_K_cast] at H
    simpa only [two_mul] using H
  have hAB':∀ a b:OIndex,(spin7K i j*(σ • spin7K k l)) a b=(1:Matrix OIndex OIndex ℝ) a b-2*(octPlaneP r a b:ℝ):=by
    intro a b
    have H:=congrArg (fun M:Matrix OIndex OIndex ℤ=>(M a b:ℝ)) hAB
    simp only [spin7OctA,spin7OctB,Matrix.mul_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,two_smul,Int.cast_sub,Int.cast_add,Int.cast_sum,Int.cast_mul,spin7_K_cast] at H
    simpa only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,two_mul,Matrix.one_apply,apply_ite Int.cast,Int.cast_one,Int.cast_zero] using H
  have he:spin7SimpleRotation i j u v*spin7SimpleRotation k l u (σ*v)=octRotation r c s:=by
    unfold spin7SimpleRotation
    rw [add_mul,mul_add,mul_add]
    simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,smul_smul]
    ext a b
    have hB:=hAB' a b
    rw [Matrix.mul_smul,Matrix.smul_apply] at hB
    unfold octRotation octRotCoeff
    norm_num only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Int.cast_sub, show (1:Fin 3)≠0 by decide,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,if_neg,if_pos]
    have hone : ((1:Matrix OIndex OIndex ℤ) a b:ℝ)=(1:Matrix OIndex OIndex ℝ) a b := by simp [Matrix.one_apply]
    rw [hone,←hc,←hs]
    rw [smul_eq_mul] at hB
    linear_combination u*v*(hA' a b) + v^2*hB + ((1:Matrix OIndex OIndex ℝ) a b - (octPlaneP r a b:ℝ))*hu
  rw [←he]
  exact ActualSpin7Group.mul (ActualSpin7Group.rotation i j hi u v hu)
    (ActualSpin7Group.rotation k l hj u (σ*v) hV)

theorem octComp_in_Spin7 {A:Matrix OIndex OIndex ℝ} (hA:OctCompGenerated A):ActualSpin7Group A:=by
  induction hA with
  | one=>exact ActualSpin7Group.one
  | rotation r c s h=>exact spin7CompRotation r c s h
  | mul _ _ hA hB=>exact ActualSpin7Group.mul hA hB
  | inverse _ hA=>exact ActualSpin7Group.inverse hA

end
end HomogeneousRanders
