import HomogeneousRanders.ActualSpin9Clifford
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix

theorem sphereMatrix_dot_transpose {ι:Type*} [Fintype ι] (A:Matrix ι ι ℝ) (x y:Vec ι):
    dot (A.mulVec x) y=dot x (A.transpose.mulVec y):=by
  unfold dot Matrix.mulVec dotProduct
  simp_rw [Finset.sum_mul,Finset.mul_sum,Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i hi;apply Finset.sum_congr rfl;intros;ring

def spin9UpperBase:Vec (Fin 8):=fun i=>if i=0 then 1 else 0

def spin9Join (u v:Vec (Fin 8)):Vec Spin9Index:=fun i=>if i.1=0 then u i.2 else v i.2

def spin9Base:Vec Spin9Index:=spin9Join spin9UpperBase 0

def spin9Embed8 (u:Vec (Fin 8)):Vec (Fin 9):=fun i=>if h:i.val=0 then 0 else u ⟨i.val-1,by omega⟩
def spin9Axis0:Vec (Fin 9):=fun i=>if i=0 then 1 else 0

theorem spin9_join_dot (u v u' v':Vec (Fin 8)):
    dot (spin9Join u v) (spin9Join u' v')=dot u u'+dot v v':=by
  unfold dot spin9Join;rw [Fintype.sum_prod_type,Fin.sum_univ_two];simp

theorem spin9_upper_base_unit:dot spin9UpperBase spin9UpperBase=1:=by simp [dot,spin9UpperBase]

theorem spin9_base_unit:OnSphere spin9Base:=by
  unfold OnSphere spin9Base;rw [spin9_join_dot,spin9_upper_base_unit];simp [dot]

theorem spin9_embed_dot (u v:Vec (Fin 8)):dot (spin9Embed8 u) (spin9Embed8 v)=dot u v:=by
  unfold dot;rw [Fin.sum_univ_succ];simp [spin9Embed8]

theorem spin9_embed_axis (a:Vec (Fin 8)):dot (spin9Embed8 a) spin9Axis0=0:=by
  unfold dot spin9Embed8 spin9Axis0
  apply Finset.sum_eq_zero;intro i hi;by_cases h:i=0 <;> simp [h]

theorem spin9_axis_unit:dot spin9Axis0 spin9Axis0=1:=by simp [dot,spin9Axis0]

def spin9C (a:Vec (Fin 8)):Matrix (Fin 8) (Fin 8) ℝ:=
  ∑ i,a i • (fun r s=>(spin9CInt i r s:ℝ))

theorem spin9Clifford_embed_action (a u v:Vec (Fin 8)):
    (spin9Clifford (spin9Embed8 a)).mulVec (spin9Join u v)=
      spin9Join ((spin9C a).mulVec v) ((spin9C a).transpose.mulVec u):=by
  funext r;rcases r with ⟨i,j⟩
  fin_cases i <;>
    simp [spin9Clifford,spin9Embed8,spin9C,spin9P,spin9PInt,spin9Join,Matrix.mulVec,dotProduct,
      Matrix.sum_apply,Matrix.transpose_apply,Fin.sum_univ_succ,Fintype.sum_prod_type]

theorem spin9Clifford_axis_action (u v:Vec (Fin 8)):
    (spin9Clifford spin9Axis0).mulVec (spin9Join u v)=spin9Join u (-v):=by
  have h0 : spin9Clifford spin9Axis0 = spin9P 0 := by simp [spin9Clifford,spin9Axis0,ite_smul]
  rw [h0]
  funext r;rcases r with ⟨i,j⟩
  fin_cases i <;>
    simp [spin9P,spin9PInt,spin9Join,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.one_apply]

theorem spin9Clifford_add (a b:Vec (Fin 9)):spin9Clifford (a+b)=spin9Clifford a+spin9Clifford b:=by
  unfold spin9Clifford;simp [add_smul,Finset.sum_add_distrib]

theorem spin9Clifford_smul (r:ℝ) (a:Vec (Fin 9)):spin9Clifford (r • a)=r • spin9Clifford a:=by
  unfold spin9Clifford
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl;intro i hi;simp [smul_smul]

theorem spin9C_norm_left (a u:Vec (Fin 8)):
    dot ((spin9C a).transpose.mulVec u) ((spin9C a).transpose.mulVec u)=dot a a*dot u u:=by
  let A:=spin9Clifford (spin9Embed8 a)
  let x:=spin9Join u 0
  have H:dot (A.mulVec x) (A.mulVec x)=dot a a*dot x x:=by
    rw [sphereMatrix_dot_transpose,spin9Clifford_symm,Matrix.mulVec_mulVec,spin9Clifford_square,spin9_embed_dot,Matrix.smul_mulVec,Matrix.one_mulVec,dotSmulRight]
  rw [show A.mulVec x=spin9Join 0 ((spin9C a).transpose.mulVec u) by rw [spin9Clifford_embed_action,Matrix.mulVec_zero],
    spin9_join_dot,spin9_join_dot] at H
  simpa [x,dot] using H

theorem spin9C_norm_right (a u:Vec (Fin 8)):
    dot ((spin9C a).mulVec u) ((spin9C a).mulVec u)=dot a a*dot u u:=by
  let A:=spin9Clifford (spin9Embed8 a)
  let x:=spin9Join 0 u
  have H:dot (A.mulVec x) (A.mulVec x)=dot a a*dot x x:=by
    rw [sphereMatrix_dot_transpose,spin9Clifford_symm,Matrix.mulVec_mulVec,spin9Clifford_square,spin9_embed_dot,Matrix.smul_mulVec,Matrix.one_mulVec,dotSmulRight]
  rw [show A.mulVec x=spin9Join ((spin9C a).mulVec u) 0 by rw [spin9Clifford_embed_action,Matrix.mulVec_zero],
    spin9_join_dot,spin9_join_dot] at H
  simpa [x,dot] using H

def spin9AtBaseLinear:Vec (Fin 8)→ₗ[ℝ]Vec (Fin 8) where
  toFun:=fun a=>(spin9C a).transpose.mulVec spin9UpperBase
  map_add':=by
    intro a b;funext i
    simp [spin9C,Matrix.transpose_apply,Matrix.mulVec,dotProduct,Matrix.sum_apply,add_smul,Finset.sum_add_distrib,add_mul]
  map_smul':=by
    intro r a;funext i
    simp [spin9C,Matrix.transpose_apply,Matrix.mulVec,dotProduct,Matrix.sum_apply,←Finset.mul_sum,mul_assoc]

theorem spin9AtBase_norm (a:Vec (Fin 8)):dot (spin9AtBaseLinear a) (spin9AtBaseLinear a)=dot a a:=by
  change dot ((spin9C a).transpose.mulVec spin9UpperBase) ((spin9C a).transpose.mulVec spin9UpperBase)=_
  rw [spin9C_norm_left,spin9_upper_base_unit,mul_one]

theorem spin9AtBase_bijective:Function.Bijective spin9AtBaseLinear:=by
  have hinj:Function.Injective spin9AtBaseLinear:=by
    intro a b h
    have H:spin9AtBaseLinear (a-b)=0:=by rw [map_sub,h,sub_self]
    have h0:=spin9AtBase_norm (a-b)
    rw [H] at h0
    exact sub_eq_zero.mp (roundDotSelfZero _ (by simpa [dot] using h0.symm))
  exact ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).1 hinj⟩

def spin9CActLinear (a:Vec (Fin 8)):Vec (Fin 8)→ₗ[ℝ]Vec (Fin 8) where
  toFun:=(spin9C a).mulVec
  map_add':=by intro u v;exact Matrix.mulVec_add _ _ _
  map_smul':=by intro r u;exact Matrix.mulVec_smul _ _ _

theorem spin9CAct_bijective (a:Vec (Fin 8)) (ha:dot a a=1):Function.Bijective (spin9CActLinear a):=by
  have hi:Function.Injective (spin9CActLinear a):=by
    intro u v he
    have h0:spin9CActLinear a (u-v)=0:=by rw [map_sub,he,sub_self]
    have H:=spin9C_norm_right a (u-v)
    change dot (spin9CActLinear a (u-v)) (spin9CActLinear a (u-v))=_ at H
    rw [h0,ha,one_mul] at H
    exact sub_eq_zero.mp (roundDotSelfZero _ (by simpa [dot] using H.symm))
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).1 hi⟩

theorem spin9_bilinear_from_norm {ι:Type*} [Fintype ι] (L:Vec ι→ₗ[ℝ]Vec ι)
    (h:∀ z,dot (L z) (L z)=dot z z) (x y:Vec ι):
    dot (L x) (L y)=dot x y:=by
  have H:=h (x+y)
  rw [map_add,dotAddLeft,dotAddRight,dotAddRight,dotAddLeft,dotAddRight,dotAddRight,h,h,
    dotSwapActual (L y) (L x),dotSwapActual y x] at H
  linarith

theorem spin9AtBase_pairing (a b:Vec (Fin 8)):
    dot (spin9AtBaseLinear a) (spin9AtBaseLinear b)=dot a b:=
  spin9_bilinear_from_norm spin9AtBaseLinear spin9AtBase_norm a b

theorem spin9CAct_pairing (a:Vec (Fin 8)) (ha:dot a a=1) (u v:Vec (Fin 8)):
    dot (spin9CActLinear a u) (spin9CActLinear a v)=dot u v:=
  spin9_bilinear_from_norm (spin9CActLinear a) (fun z=>by change dot ((spin9C a).mulVec z) ((spin9C a).mulVec z)=_;rw [spin9C_norm_right,ha,one_mul]) u v

theorem spin9_CaCaT_base (a:Vec (Fin 8)) (ha:dot a a=1):
    spin9CActLinear a (spin9AtBaseLinear a)=spin9UpperBase:=by
  have H:=congrArg (fun M:Matrix Spin9Index Spin9Index ℝ=>M.mulVec spin9Base)
    (spin9Clifford_square (spin9Embed8 a))
  dsimp only at H
  rw [←Matrix.mulVec_mulVec,spin9Base,spin9Clifford_embed_action,Matrix.mulVec_zero,spin9Clifford_embed_action,spin9_embed_dot,ha,one_smul,Matrix.one_mulVec] at H
  exact funext fun i=>congrFun H (0,i)

theorem spin9_CW_at_base (n:Vec Spin9Index) (hn:Tangent spin9Base n) (hnu:dot n n=1):
    ∃ a b:Vec (Fin 9),dot a a=1 ∧ dot b b=1 ∧ dot a b=0 ∧ (spin9Bivector a b).mulVec spin9Base=n:=by
  let u:Vec (Fin 8):=fun i=>n (0,i)
  let v:Vec (Fin 8):=fun i=>n (1,i)
  have hnUV:n=spin9Join u v:=by funext p;rcases p with ⟨j,i⟩;fin_cases j <;> simp [spin9Join,u,v]
  have hu:dot spin9UpperBase u=0:=by
    rw [hnUV] at hn
    change dot (spin9Join spin9UpperBase 0) (spin9Join u v)=0 at hn
    rw [spin9_join_dot] at hn;simpa [dot] using hn
  have hUV:dot u u+dot v v=1:=by rwa [hnUV,spin9_join_dot] at hnu
  let r:=roundLength v
  have hr:0≤r:=Real.sqrt_nonneg _
  have hr2:r^2=dot v v:=Real.sq_sqrt (roundDotSelfNonneg v)
  have ha:∃ a:Vec (Fin 8),dot a a=1 ∧ r • spin9AtBaseLinear a=v:=by
    by_cases hv:v=0
    · refine ⟨spin9UpperBase,spin9_upper_base_unit,?_⟩
      simp [r,hv,roundLength,dot]
    · have hr0:0<r:=roundLengthPositive v hv
      obtain ⟨a,ha⟩:=spin9AtBase_bijective.2 (r⁻¹ • v)
      have H:=spin9AtBase_norm a
      rw [ha,dotSmulLeft,dotSmulRight,←hr2] at H
      refine ⟨a,?_,?_⟩
      · field_simp [hr0.ne'] at H;exact H.symm
      · rw [ha,smul_smul,mul_inv_cancel₀ hr0.ne',one_smul]
  obtain ⟨a,ha,hav⟩:=ha
  obtain ⟨d,hd⟩:=(spin9CAct_bijective a ha).2 u
  obtain ⟨b,hb⟩:=spin9AtBase_bijective.2 d
  have hAb:dot a b=0:=by
    rw [←spin9AtBase_pairing a b,←spin9CAct_pairing a ha,spin9_CaCaT_base a ha,hb,hd,hu]
  have hbb:dot b b=dot u u:=by
    rw [←spin9AtBase_norm b,←spin9CAct_pairing a ha,hb,hd]
  let A:=spin9Embed8 a
  let B:=spin9Embed8 b+r • spin9Axis0
  have hB:dot B B=1:=by
    unfold B
    rw [dotAddLeft,dotAddRight,dotAddRight,dotSmulLeft,dotSmulRight,dotSmulRight,dotSmulLeft,
      spin9_embed_dot,spin9_embed_axis,dotSwapActual spin9Axis0 (spin9Embed8 b),spin9_embed_axis,spin9_axis_unit,hbb]
    nlinarith
  have hAB:dot A B=0:=by unfold A B;rw [dotAddRight,dotSmulRight,spin9_embed_dot,spin9_embed_axis,hAb];ring
  refine ⟨A,B,by unfold A;rw [spin9_embed_dot,ha],hB,hAB,?_⟩
  unfold spin9Bivector A B
  rw [←Matrix.mulVec_mulVec,spin9Clifford_add,spin9Clifford_smul,Matrix.add_mulVec,Matrix.smul_mulVec,spin9Base,
    spin9Clifford_axis_action,spin9Clifford_embed_action,Matrix.mulVec_zero]
  have hjoin:spin9Join 0 ((spin9C b).transpose.mulVec spin9UpperBase)+r • spin9Join spin9UpperBase (-0)=
      spin9Join (r • spin9UpperBase) (spin9AtBaseLinear b):=by
    funext p;rcases p with ⟨j,i⟩;fin_cases j <;> simp [spin9Join,spin9AtBaseLinear]
  rw [hjoin,spin9Clifford_embed_action]
  have hup:(spin9C a).mulVec (spin9AtBaseLinear b)=u:=by rw [hb];exact hd
  have hlow:(spin9C a).transpose.mulVec (r • spin9UpperBase)=v:=by rw [Matrix.mulVec_smul];exact hav
  rw [hup,hlow,←hnUV]

end
end HomogeneousRanders
