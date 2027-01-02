import HomogeneousRanders.SpAction
import HomogeneousRanders.RoundOrthogonalAction
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Concrete complex standard sphere actions. This file does not assume
the classification of all compact transitive sphere actions. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix

abbrev CIndex (l:ℕ):=Fin l×Fin 2
abbrev CVector (l:ℕ):=Fin l→ℂ

def cFromReal {l:ℕ} (x:Vec (CIndex l)):CVector l:=fun i=>⟨x (i,0),x (i,1)⟩
def cToReal {l:ℕ} (z:CVector l):Vec (CIndex l):=fun p=>if p.2=0 then (z p.1).re else (z p.1).im

theorem c_real_roundtrip {l:ℕ} (x:Vec (CIndex l)):cToReal (cFromReal x)=x:=by
  funext p;rcases p with ⟨i,j⟩;fin_cases j <;> simp [cToReal,cFromReal]

theorem c_complex_roundtrip {l:ℕ} (z:CVector l):cFromReal (cToReal z)=z:=by
  funext i;apply Complex.ext <;> simp [cFromReal,cToReal]

def cHerm {l:ℕ} (x y:CVector l):ℂ:=∑ i,star (x i)*y i

theorem cHerm_real_dot {l:ℕ} (x y:CVector l):(cHerm x y).re=dot (cToReal x) (cToReal y):=by
  unfold cHerm dot
  rw [← Complex.coe_reAddGroupHom,map_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  simp [cToReal,Fin.sum_univ_two,Complex.mul_re]

theorem cHerm_conj {l:ℕ} (x y:CVector l):star (cHerm x y)=cHerm y x:=by
  unfold cHerm;rw [star_sum]
  apply Finset.sum_congr rfl
  intro i hi;simp [mul_comm]

theorem cHerm_add_right {l:ℕ} (x y z:CVector l):cHerm x (y+z)=cHerm x y+cHerm x z:=by
  simp [cHerm,mul_add,Finset.sum_add_distrib]

theorem cHerm_sub_right {l:ℕ} (x y z:CVector l):cHerm x (y-z)=cHerm x y-cHerm x z:=by
  simp [cHerm,mul_sub,Finset.sum_sub_distrib]

theorem cHerm_smul_right {l:ℕ} (x y:CVector l) (a:ℂ):cHerm x (a • y)=a*cHerm x y:=by
  unfold cHerm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi;simp;ring

theorem cHerm_add_left {l:ℕ} (x y z:CVector l):cHerm (x+y) z=cHerm x z+cHerm y z:=by
  rw [←cHerm_conj z (x+y),cHerm_add_right,star_add,cHerm_conj,cHerm_conj]

theorem cHerm_sub_left {l:ℕ} (x y z:CVector l):cHerm (x-y) z=cHerm x z-cHerm y z:=by
  rw [←cHerm_conj z (x-y),cHerm_sub_right,star_sub,cHerm_conj,cHerm_conj]

theorem cHerm_smul_left {l:ℕ} (x y:CVector l) (a:ℂ):cHerm (a • x) y=star a*cHerm x y:=by
  rw [←cHerm_conj y (a • x),cHerm_smul_right,star_mul',cHerm_conj]

theorem cHerm_self_real {l:ℕ} (x:CVector l):cHerm x x=((dot (cToReal x) (cToReal x):ℝ):ℂ):=by
  apply Complex.ext
  · exact cHerm_real_dot x x
  · unfold cHerm; rw [← Complex.coe_imAddGroupHom,map_sum];simp [Complex.mul_im,mul_comm]

theorem cHerm_self_pos {l:ℕ} (x:CVector l) (hx:x≠0):0<(cHerm x x).re:=by
  rw [cHerm_real_dot]
  apply roundDotSelfPositive
  intro H;apply hx
  have h:=congrArg cFromReal H
  simpa [c_complex_roundtrip,cFromReal,cToReal] using h

def complexLineTurn {l:ℕ} (e:CVector l) (a:ℂ) (z:CVector l):CVector l:=
  z+((a-1)*cHerm e z) • e

theorem complexLineTurn_herm {l:ℕ} (e:CVector l) (he:cHerm e e=1) (a:ℂ) (ha:‖a‖=1) (z w:CVector l):
    cHerm (complexLineTurn e a z) (complexLineTurn e a w)=cHerm z w:=by
  have hA:star a*a=1:=by rw [Complex.star_def,←Complex.normSq_eq_conj_mul_self,←Complex.sq_norm,ha];norm_num
  unfold complexLineTurn
  rw [cHerm_add_left,cHerm_add_right,cHerm_add_right,cHerm_smul_right,cHerm_smul_left,cHerm_smul_left,cHerm_smul_right,he]
  rw [←cHerm_conj e z,star_mul',star_sub,star_one]
  linear_combination (star (cHerm e z)*cHerm e w)*hA

theorem complexLineTurn_comp {l:ℕ} (e:CVector l) (he:cHerm e e=1) (a b:ℂ) (z:CVector l):
    complexLineTurn e a (complexLineTurn e b z)=complexLineTurn e (a*b) z:=by
  unfold complexLineTurn
  rw [cHerm_add_right,cHerm_smul_right,he,mul_one]
  funext i;simp;ring

theorem complexLineTurn_one {l:ℕ} (e z:CVector l):complexLineTurn e 1 z=z:=by simp [complexLineTurn]

theorem complexLineTurn_surjective {l:ℕ} (e:CVector l) (he:cHerm e e=1) (a:ℂ) (ha:‖a‖=1):
    Function.Surjective (complexLineTurn e a):=by
  have hA:a≠0:=by intro H;rw [H,norm_zero] at ha;norm_num at ha
  intro z;refine ⟨complexLineTurn e a⁻¹ z,?_⟩
  rw [complexLineTurn_comp e he,mul_inv_cancel₀ hA,complexLineTurn_one]

theorem complexLineTurn_fix {l:ℕ} (e z:CVector l) (a:ℂ) (h:cHerm e z=0):complexLineTurn e a z=z:=by
  simp [complexLineTurn,h]

theorem complexLineTurn_axis {l:ℕ} (e:CVector l) (he:cHerm e e=1) (a:ℂ):
    complexLineTurn e a e=a • e:=by
  unfold complexLineTurn;rw [he,mul_one]
  funext i;simp;ring

def complexLineMatrix {l:ℕ} (e:CVector l) (a:ℂ):Matrix (Fin l) (Fin l) ℂ:=
  1+Matrix.replicateCol Unit (fun i=>(a-1)*e i)*Matrix.replicateRow Unit (fun i=>star (e i))

theorem complexLineMatrix_action {l:ℕ} (e z:CVector l) (a:ℂ):
    (complexLineMatrix e a).mulVec z=complexLineTurn e a z:=by
  funext i
  unfold complexLineMatrix complexLineTurn cHerm
  rw [Matrix.add_mulVec,Matrix.one_mulVec]
  simp [Matrix.mulVec,dotProduct,Matrix.mul_apply,Matrix.replicateCol,Matrix.replicateRow,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intros;ring

theorem complexLineMatrix_det {l:ℕ} (e:CVector l) (he:cHerm e e=1) (a:ℂ):
    (complexLineMatrix e a).det=a:=by
  unfold complexLineMatrix
  rw [Matrix.det_one_add_replicateCol_mul_replicateRow]
  change 1+∑ i,star (e i)*((a-1)*e i)=a
  have H:∑ i,star (e i)*((a-1)*e i)=(a-1)*cHerm e e:=by
    unfold cHerm;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i hi;ring
  rw [H,he,mul_one];ring

def ComplexUnitaryMatrix {l:ℕ} (A:Matrix (Fin l) (Fin l) ℂ):Prop:=
  Function.Surjective A.mulVec ∧ ∀ z w,cHerm (A.mulVec z) (A.mulVec w)=cHerm z w

def complexMatrixAct {l:ℕ} (A:Matrix (Fin l) (Fin l) ℂ) (x:Vec (CIndex l)):Vec (CIndex l):=
  cToReal (A.mulVec (cFromReal x))

theorem complexUnitary_real_pairing {l:ℕ} (A:Matrix (Fin l) (Fin l) ℂ) (hA:ComplexUnitaryMatrix A)
    (x y:Vec (CIndex l)):dot (complexMatrixAct A x) (complexMatrixAct A y)=dot x y:=by
  unfold complexMatrixAct
  rw [←cHerm_real_dot,hA.2,cHerm_real_dot,c_real_roundtrip,c_real_roundtrip]

theorem complexUnitary_real_surjective {l:ℕ} (A:Matrix (Fin l) (Fin l) ℂ) (hA:ComplexUnitaryMatrix A):
    Function.Surjective (complexMatrixAct A):=by
  intro y;obtain ⟨z,hz⟩:=hA.1 (cFromReal y)
  refine ⟨cToReal z,?_⟩
  simp [complexMatrixAct,c_complex_roundtrip,hz,c_real_roundtrip]

def ComplexStandardInvariant {l:ℕ} (special:Bool) (F:SphereMetric (CIndex l)):Prop:=
  ∀ A:Matrix (Fin l) (Fin l) ℂ,ComplexUnitaryMatrix A→(special=true→A.det=1)→
    ∀ x y,OnSphere x→Tangent x y→F.F (complexMatrixAct A x) (complexMatrixAct A y)=F.F x y

theorem complexLineMatrix_unitary {l:ℕ} (e:CVector l) (he:cHerm e e=1) (a:ℂ) (ha:‖a‖=1):
    ComplexUnitaryMatrix (complexLineMatrix e a):=by
  refine ⟨?_,fun z w=>?_⟩
  · intro z;obtain ⟨u,hu⟩:=complexLineTurn_surjective e he a ha z
    exact ⟨u,(complexLineMatrix_action e u a).trans hu⟩
  · simp_rw [complexLineMatrix_action]
    exact complexLineTurn_herm e he a ha z w

theorem complexUnitary_comp {l:ℕ} (A B:Matrix (Fin l) (Fin l) ℂ)
    (ha:ComplexUnitaryMatrix A) (hb:ComplexUnitaryMatrix B):ComplexUnitaryMatrix (A*B):=by
  refine ⟨?_,fun x y=>?_⟩
  · intro z;obtain ⟨u,hu⟩:=ha.1 z;obtain ⟨v,hv⟩:=hb.1 u
    exact ⟨v,by rw [←Matrix.mulVec_mulVec,hv,hu]⟩
  · rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,ha.2,hb.2]

theorem complex_support_invariant {l:ℕ} (special:Bool) (F:SphereMetric (CIndex l)) (hF:ComplexStandardInvariant special F)
    (A:Matrix (Fin l) (Fin l) ℂ) (hA:ComplexUnitaryMatrix A) (hdet:special=true→A.det=1)
    (x p:Vec (CIndex l)) (hx:OnSphere x):
    support F.F (complexMatrixAct A x) (complexMatrixAct A p)=support F.F x p:=
  supportInvariantUnderPairingMap F (complexMatrixAct A) (complexUnitary_real_surjective A hA)
    (complexUnitary_real_pairing A hA) (hF A hA hdet) x p hx

end
end HomogeneousRanders
