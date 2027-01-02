import HomogeneousRanders.ActualSpin9Action

namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped Matrix BigOperators

def spin9Basis (i:Fin 9):Vec (Fin 9):=fun j=>if j=i then 1 else 0

private def spin9MaskSparseRow (i : Fin 9) (s : Spin9Index) : Spin9Index :=
  if i.val=0 then s else
    ((if s.1=0 then 1 else 0),
      if h:i.val≤1 then s.2 else spin9JPerm ⟨i.val-2,by omega⟩ s.2)

private def spin9MaskSparseSign (i : Fin 9) (s : Spin9Index) : ℤ :=
  if i.val=0 then (if s.1=0 then 1 else -1) else
    if h:i.val≤1 then 1 else
      if s.1=0 then -spin9JSign ⟨i.val-2,by omega⟩ s.2
      else spin9JSign ⟨i.val-2,by omega⟩ s.2

set_option maxRecDepth 100000 in
theorem spin9MaskSparseEntry :
    ∀ i : Fin 9, ∀ r s : Spin9Index,
      spin9PInt i r s = if r=spin9MaskSparseRow i s then spin9MaskSparseSign i s else 0 := by
  intro i
  fin_cases i <;> decide


theorem spin9MaskColumn (M:Matrix Spin9Index Spin9Index ℤ) (i:Fin 9) (r s:Spin9Index) :
    (M * spin9PInt i) r s = M r (spin9MaskSparseRow i s) * spin9MaskSparseSign i s := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (spin9MaskSparseRow i s)]
  · rw [spin9MaskSparseEntry,if_pos rfl]
  · intro j _ hj
    rw [spin9MaskSparseEntry,if_neg hj,mul_zero]
  · simp

theorem spin9MaskFourEntry (a b c d:Fin 9) (r s:Spin9Index) :
    ((spin9PInt a * spin9PInt b) * (spin9PInt c * spin9PInt d)) r s =
    let t := spin9MaskSparseRow d s
    let u := spin9MaskSparseRow c t
    let v := spin9MaskSparseRow b u
    (if r = spin9MaskSparseRow a v then spin9MaskSparseSign a v else 0) *
      spin9MaskSparseSign b u * spin9MaskSparseSign c t * spin9MaskSparseSign d s := by
  rw [← Matrix.mul_assoc,spin9MaskColumn,spin9MaskColumn,spin9MaskColumn,spin9MaskSparseEntry]

theorem spin9Basis_unit (i:Fin 9):dot (spin9Basis i) (spin9Basis i)=1:=by simp [dot,spin9Basis]

theorem spin9Basis_orth (i j:Fin 9) (h:i≠j):dot (spin9Basis i) (spin9Basis j)=0:=by simp [dot,spin9Basis,h.symm]

theorem spin9Clifford_basis (i:Fin 9):spin9Clifford (spin9Basis i)=spin9P i:=by
  classical
  unfold spin9Clifford spin9Basis
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj h; simp [h]
  · simp

theorem spin9Generated_pair (i j:Fin 9) (h:i≠j):Spin9Generated (spin9P i*spin9P j):=by
  have H:=spin9Generated_rotation (spin9Basis i) (spin9Basis j) (spin9Basis_unit i) (spin9Basis_unit j) (spin9Basis_orth i j h) (Real.pi/2)
  unfold spin9SimpleRotation spin9Bivector at H
  rwa [Real.cos_pi_div_two,Real.sin_pi_div_two,zero_smul,one_smul,zero_add,spin9Clifford_basis,spin9Clifford_basis] at H

def spin9MaskIndices:Fin 4→Fin 4→Fin 9:=
  ![![1,2,7,8],![1,4,6,7],![2,3,6,7],![2,4,5,7]]

def spin9MaskInt (i:Fin 4):Matrix Spin9Index Spin9Index ℤ:=
  (spin9PInt (spin9MaskIndices i 0)*spin9PInt (spin9MaskIndices i 1))*
  (spin9PInt (spin9MaskIndices i 2)*spin9PInt (spin9MaskIndices i 3))

def spin9Mask (i:Fin 4):Matrix Spin9Index Spin9Index ℝ:=
  (spin9P (spin9MaskIndices i 0)*spin9P (spin9MaskIndices i 1))*
  (spin9P (spin9MaskIndices i 2)*spin9P (spin9MaskIndices i 3))

set_option maxRecDepth 100000 in
theorem spin9MaskInt_diagonal:∀ i:Fin 4,∀ r s:Spin9Index,r≠s→spin9MaskInt i r s=0:=by
  unfold spin9MaskInt
  simp_rw [spin9MaskFourEntry]
  intro i
  fin_cases i <;> decide

set_option maxRecDepth 100000 in
theorem spin9MaskInt_fixes_zero:∀ i:Fin 4,spin9MaskInt i (0,0) (0,0)=1:=by
  unfold spin9MaskInt
  simp_rw [spin9MaskFourEntry]
  intro i
  fin_cases i <;> decide

set_option maxRecDepth 100000 in
theorem spin9MaskInt_flips_every_other:∀ r:Spin9Index,r≠(0,0)→∃ i:Fin 4,spin9MaskInt i r r= -1:=by
  unfold spin9MaskInt
  simp_rw [spin9MaskFourEntry]
  decide

theorem spin9Mask_cast (i:Fin 4) (r s:Spin9Index):spin9Mask i r s=(spin9MaskInt i r s:ℝ):=by
  unfold spin9Mask spin9MaskInt spin9P
  simp [Matrix.mul_apply,Int.cast_sum,Int.cast_mul]

theorem spin9Mask_generated (i:Fin 4):Spin9Generated (spin9Mask i):=by
  have h1:spin9MaskIndices i 0≠spin9MaskIndices i 1:=by fin_cases i <;> decide
  have h2:spin9MaskIndices i 2≠spin9MaskIndices i 3:=by fin_cases i <;> decide
  exact spin9Generated_mul (spin9Generated_pair _ _ h1) (spin9Generated_pair _ _ h2)

theorem spin9Mask_action (i:Fin 4) (x:Vec Spin9Index) (r:Spin9Index):
    (spin9Mask i).mulVec x r=spin9Mask i r r*x r:=by
  unfold Matrix.mulVec dotProduct
  rw [Finset.sum_eq_single r]
  · intro s hs h;dsimp only;rw [spin9Mask_cast,spin9MaskInt_diagonal i r s h.symm];norm_num
  · simp

theorem spin9Base_coordinate (r:Spin9Index):spin9Base r=if r=(0,0) then 1 else 0:=by
  rcases r with ⟨i,j⟩
  fin_cases i <;> simp [spin9Base,spin9Join,spin9UpperBase]

theorem spin9Mask_fixes_base (i:Fin 4):(spin9Mask i).mulVec spin9Base=spin9Base:=by
  funext r;rw [spin9Mask_action,spin9Base_coordinate]
  by_cases h:r=(0,0)
  · rw [h,if_pos rfl,spin9Mask_cast,spin9MaskInt_fixes_zero];norm_num
  · simp [h]

theorem spin9_stabilizer_fixed_base (y:Vec Spin9Index) (hy:OnSphere y)
    (h:∀ A:Matrix Spin9Index Spin9Index ℝ,Spin9Generated A→A.mulVec spin9Base=spin9Base→A.mulVec y=y):
    y=spin9Base∨y= -spin9Base:=by
  have hZero:∀ r:Spin9Index,r≠(0,0)→y r=0:=by
    intro r hr
    obtain ⟨i,hi⟩:=spin9MaskInt_flips_every_other r hr
    have H:=congrFun (h (spin9Mask i) (spin9Mask_generated i) (spin9Mask_fixes_base i)) r
    rw [spin9Mask_action,spin9Mask_cast,hi] at H
    norm_num at H
    linarith
  have hform:y=y (0,0) • spin9Base:=by
    funext r
    rw [Pi.smul_apply,spin9Base_coordinate]
    by_cases h:r=(0,0)
    · simp [h]
    · rw [if_neg h,hZero r h];simp
  have hY: y (0,0)^2=1:=by
    have H:=hy
    change dot y y=1 at H
    rw [hform,dotSmulLeft,dotSmulRight,spin9_base_unit,mul_one,←sq] at H
    exact H
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show y (0,0)^2=(1:ℝ)^2 by simpa using hY) with h1|h2
  · left;rw [hform,h1,one_smul]
  · right;rw [hform,h2,neg_one_smul]

theorem spin9_stabilizer_fixed_points (x y:Vec Spin9Index) (hx:OnSphere x) (hy:OnSphere y)
    (h:∀ A:Matrix Spin9Index Spin9Index ℝ,Spin9Generated A→A.mulVec x=x→A.mulVec y=y):
    y=x∨y= -x:=by
  obtain ⟨A,hA,hAx⟩:=spin9_generated_transitive_base x hx
  let z:=A.transpose.mulVec y
  have hz:OnSphere z:=by unfold OnSphere z;rw [spin9Generated_pairing (spin9Generated_transpose hA)];exact hy
  have hZ:∀ B:Matrix Spin9Index Spin9Index ℝ,Spin9Generated B→B.mulVec spin9Base=spin9Base→B.mulVec z=z:=by
    intro B hB hBx
    let C:=A*B*A.transpose
    have hC:=spin9Generated_mul (spin9Generated_mul hA hB) (spin9Generated_transpose hA)
    have hxC:C.mulVec x=x:=by
      unfold C;rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,←hAx,Matrix.mulVec_mulVec _ A.transpose A,
        spin9Generated_orthogonal hA,Matrix.one_mulVec,hBx]
    have hyC:=h C hC hxC
    have H:=congrArg (fun v:Vec Spin9Index=>A.transpose.mulVec v) hyC
    dsimp only [C] at H
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,spin9Generated_orthogonal hA,Matrix.one_mulVec] at H
    exact H
  rcases spin9_stabilizer_fixed_base z hz hZ with h1|h2
  · left
    have H:=congrArg (fun v:Vec Spin9Index=>A.mulVec v) h1
    dsimp only [z] at H;rw [Matrix.mulVec_mulVec,spin9Generated_orthogonal_right hA,Matrix.one_mulVec,hAx] at H;exact H
  · right
    have H:=congrArg (fun v:Vec Spin9Index=>A.mulVec v) h2
    dsimp only [z] at H;rw [Matrix.mulVec_mulVec,spin9Generated_orthogonal_right hA,Matrix.one_mulVec,Matrix.mulVec_neg,hAx] at H;exact H

theorem spin9_greatcircle_group_orbit (x n:Vec Spin9Index) (hx:OnSphere x) (hn:Tangent x n) (hnu:dot n n=1):
    ∀ t:ℝ,∃ A:Matrix Spin9Index Spin9Index ℝ,Spin9Generated A ∧
      A.mulVec x=Real.cos t • x+Real.sin t • n ∧
      A.mulVec n=(-Real.sin t) • x+Real.cos t • n:=by
  obtain ⟨R,hR,hRx⟩:=spin9_generated_transitive_base x hx
  let u:=R.transpose.mulVec n
  have hU:dot u u=1:=by unfold u;rw [spin9Generated_pairing (spin9Generated_transpose hR)];exact hnu
  have hu:Tangent spin9Base u:=by
    unfold Tangent u
    rw [←sphereMatrix_dot_transpose,hRx];exact hn
  obtain ⟨a,b,ha,hb,hab,hMap⟩:=spin9_CW_at_base u hu hU
  have hN:(spin9Bivector a b).mulVec u= -spin9Base:=by
    rw [←hMap,Matrix.mulVec_mulVec,spin9Bivector_square ha hb hab,Matrix.neg_mulVec,Matrix.one_mulVec]
  intro t
  let S:=spin9SimpleRotation a b t
  let A:=R*S*R.transpose
  have hA:=spin9Generated_mul (spin9Generated_mul hR (spin9Generated_rotation a b ha hb hab t)) (spin9Generated_transpose hR)
  refine ⟨A,hA,?_,?_⟩
  · unfold A S
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,←hRx,Matrix.mulVec_mulVec _ R.transpose R,spin9Generated_orthogonal hR,Matrix.one_mulVec,
      spin9Rotation_base_formula,hMap,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,hRx]
    unfold u;rw [Matrix.mulVec_mulVec,spin9Generated_orthogonal_right hR,Matrix.one_mulVec]
  · unfold A S
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,show R.transpose.mulVec n=u from rfl,spin9Rotation_base_formula,hN,
      Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_neg,hRx]
    unfold u;rw [Matrix.mulVec_mulVec,spin9Generated_orthogonal_right hR,Matrix.one_mulVec,smul_neg,neg_smul]
    abel

end
end HomogeneousRanders
