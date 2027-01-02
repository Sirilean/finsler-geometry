import HomogeneousRanders.ActualComplexAction

/-! Standard real Spin(9) Clifford matrices on R8⊕R8.
The seven integer signed permutations encode left multiplication by
the imaginary Cayley-Dickson basis. Every matrix identity is an exact
finite integer proposition subsequently cast to ℝ; no approximate
numerical evidence or group classification is used. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix

abbrev Spin9Index:=Fin 2×Fin 8

def spin9JPerm:Fin 7→Fin 8→Fin 8:=
  ![![1,0,3,2,5,4,7,6],
    ![2,3,0,1,6,7,4,5],
    ![3,2,1,0,7,6,5,4],
    ![4,5,6,7,0,1,2,3],
    ![5,4,7,6,1,0,3,2],
    ![6,7,4,5,2,3,0,1],
    ![7,6,5,4,3,2,1,0]]

def spin9JSign:Fin 7→Fin 8→ℤ:=
  ![![1,-1,1,-1,1,-1,-1,1],
    ![1,-1,-1,1,1,1,-1,-1],
    ![1,1,-1,-1,1,-1,1,-1],
    ![1,-1,-1,-1,-1,1,1,1],
    ![1,1,-1,1,-1,-1,-1,1],
    ![1,1,1,-1,-1,1,-1,-1],
    ![1,-1,1,1,-1,-1,1,-1]]

def spin9JInt (j:Fin 7):Matrix (Fin 8) (Fin 8) ℤ:=
  fun i k=>if i=spin9JPerm j k then spin9JSign j k else 0

def spin9CInt (i:Fin 8):Matrix (Fin 8) (Fin 8) ℤ:=
  if h:i.val=0 then 1 else spin9JInt ⟨i.val-1,by omega⟩

def spin9PInt (i:Fin 9):Matrix Spin9Index Spin9Index ℤ:=
  fun r s=>if h:i.val=0 then
      if r.1=s.1 then if r.1=0 then (1:Matrix (Fin 8) (Fin 8) ℤ) r.2 s.2 else -(1:Matrix (Fin 8) (Fin 8) ℤ) r.2 s.2 else 0
    else
      let C:=spin9CInt ⟨i.val-1,by omega⟩
      if r.1=s.1 then 0 else if r.1=0 then C r.2 s.2 else C s.2 r.2

/-! Each original integer Clifford matrix has exactly one nonzero
entry in each column. Its position and sign are computed from
the original signed Cayley-Dickson permutation; matrix sums
are then reduced by their actual one-column support. -/
private def spin9SparseRow (i : Fin 9) (s : Spin9Index) : Spin9Index :=
  if i.val=0 then s else
    ((if s.1=0 then 1 else 0),
      if h:i.val≤1 then s.2 else spin9JPerm ⟨i.val-2,by omega⟩ s.2)

private def spin9SparseSign (i : Fin 9) (s : Spin9Index) : ℤ :=
  if i.val=0 then (if s.1=0 then 1 else -1) else
    if h:i.val≤1 then 1 else
      if s.1=0 then -spin9JSign ⟨i.val-2,by omega⟩ s.2
      else spin9JSign ⟨i.val-2,by omega⟩ s.2

set_option maxRecDepth 100000 in
theorem spin9PInt_symm_entry:∀ i:Fin 9,∀ r s:Spin9Index,spin9PInt i r s=spin9PInt i s r:=by
  intro i
  fin_cases i <;> decide

set_option maxRecDepth 100000 in
private theorem spin9SparseEntry :
    ∀ i : Fin 9, ∀ r s : Spin9Index,
      spin9PInt i r s = if r=spin9SparseRow i s then spin9SparseSign i s else 0 := by
  intro i
  fin_cases i <;> decide

private theorem spin9SparseProduct (i j : Fin 9) (r s : Spin9Index) :
    (spin9PInt i * spin9PInt j) r s =
      if r=spin9SparseRow i (spin9SparseRow j s) then
        spin9SparseSign i (spin9SparseRow j s) * spin9SparseSign j s else 0 := by
  classical
  rw [Matrix.mul_apply]
  simp_rw [spin9SparseEntry]
  rw [Finset.sum_eq_single (spin9SparseRow j s)]
  · by_cases h : r=spin9SparseRow i (spin9SparseRow j s) <;> simp [h]
  · intro k hk hne
    simp [hne]
  · simp

set_option maxRecDepth 100000 in
private theorem spin9SparseSquareRow :
    ∀ i : Fin 9, ∀ s : Spin9Index, spin9SparseRow i (spin9SparseRow i s)=s := by
  intro i
  fin_cases i <;> decide

set_option maxRecDepth 100000 in
private theorem spin9SparseSquareSign :
    ∀ i : Fin 9, ∀ s : Spin9Index,
      spin9SparseSign i (spin9SparseRow i s)*spin9SparseSign i s=1 := by
  intro i
  fin_cases i <;> decide

set_option maxRecDepth 100000 in
private theorem spin9SparseCommute :
    ∀ i j : Fin 9, ∀ s : Spin9Index,
      spin9SparseRow i (spin9SparseRow j s)=spin9SparseRow j (spin9SparseRow i s) := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

set_option maxRecDepth 100000 in
private theorem spin9SparseAntiSign :
    ∀ i j : Fin 9, ∀ s : Spin9Index, i≠j →
      spin9SparseSign i (spin9SparseRow j s)*spin9SparseSign j s +
        spin9SparseSign j (spin9SparseRow i s)*spin9SparseSign i s=0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem spin9PInt_clifford_entry:∀ i j:Fin 9,∀ r s:Spin9Index,
    (spin9PInt i*spin9PInt j+spin9PInt j*spin9PInt i) r s=
      if i=j ∧ r=s then 2 else 0:=by
  intro i j r s
  rw [Matrix.add_apply,spin9SparseProduct,spin9SparseProduct]
  by_cases hij : i=j
  · subst j
    simp only [spin9SparseSquareRow,spin9SparseSquareSign,true_and]
    by_cases hrs : r=s <;> simp [hrs]
  · rw [spin9SparseCommute j i s]
    by_cases hrs : r=spin9SparseRow i (spin9SparseRow j s)
    · simpa [hrs,hij] using spin9SparseAntiSign i j s hij
    · simp [hrs,hij]

def spin9P (i:Fin 9):Matrix Spin9Index Spin9Index ℝ:=
  fun r s=>(spin9PInt i r s:ℝ)

theorem spin9P_symm (i:Fin 9):(spin9P i).transpose=spin9P i:=by
  ext r s; exact congrArg (fun k : ℤ => (k : ℝ)) (spin9PInt_symm_entry i s r)

theorem spin9P_clifford (i j:Fin 9):
    spin9P i*spin9P j+spin9P j*spin9P i=
      if i=j then (2:ℝ) • (1:Matrix Spin9Index Spin9Index ℝ) else 0:=by
  ext r s
  have H:=spin9PInt_clifford_entry i j r s
  have HR:=congrArg (fun k:ℤ=>(k:ℝ)) H
  simp only [Matrix.add_apply,Matrix.mul_apply,Int.cast_add,Int.cast_sum,Int.cast_mul] at HR
  unfold spin9P
  by_cases hij:i=j <;> by_cases hrs:r=s <;> simp [hij,hrs] at HR ⊢ <;> exact HR

def spin9Clifford (a:Vec (Fin 9)):Matrix Spin9Index Spin9Index ℝ:=∑ i,a i • spin9P i

theorem spin9Clifford_symm (a:Vec (Fin 9)):(spin9Clifford a).transpose=spin9Clifford a:=by
  unfold spin9Clifford
  ext r s
  simp [Matrix.sum_apply,Matrix.smul_apply,show ∀ i:Fin 9,spin9P i s r=spin9P i r s from
    fun i=>by simpa using congrArg (fun A:Matrix Spin9Index Spin9Index ℝ=>A r s) (spin9P_symm i)]

theorem spin9Clifford_anti (a b:Vec (Fin 9)):
    spin9Clifford a*spin9Clifford b+spin9Clifford b*spin9Clifford a=
      (2*dot a b) • (1:Matrix Spin9Index Spin9Index ℝ):=by
  unfold spin9Clifford
  have H:((∑ i:Fin 9,a i • spin9P i)*(∑ j:Fin 9,b j • spin9P j))+
      ((∑ j:Fin 9,b j • spin9P j)*(∑ i:Fin 9,a i • spin9P i))=
      ∑ i:Fin 9,∑ j:Fin 9,(a i*b j) • (spin9P i*spin9P j+spin9P j*spin9P i):=by
    simp_rw [Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
    simp_rw [mul_comm (b _) (a _),←Finset.sum_add_distrib,←smul_add]
    exact Finset.sum_comm
  rw [H]
  simp_rw [spin9P_clifford]
  unfold dot
  simp [smul_smul]
  rw [mul_comm (2:ℝ),Finset.sum_mul,Finset.sum_smul]

theorem spin9Clifford_square (a:Vec (Fin 9)):spin9Clifford a*spin9Clifford a=dot a a • (1:Matrix Spin9Index Spin9Index ℝ):=by
  have H:=spin9Clifford_anti a a
  ext i j
  have h:=congrArg (fun A:Matrix Spin9Index Spin9Index ℝ=>A i j) H
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at h ⊢
  linarith

def spin9Bivector (a b:Vec (Fin 9)):Matrix Spin9Index Spin9Index ℝ:=spin9Clifford a*spin9Clifford b

theorem spin9Bivector_skew {a b:Vec (Fin 9)} (hab:dot a b=0):
    (spin9Bivector a b).transpose= -spin9Bivector a b:=by
  have H:=spin9Clifford_anti a b
  rw [hab,mul_zero,zero_smul] at H
  unfold spin9Bivector
  rw [Matrix.transpose_mul,spin9Clifford_symm,spin9Clifford_symm]
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans H)

theorem spin9Bivector_square {a b:Vec (Fin 9)} (ha:dot a a=1) (hb:dot b b=1) (hab:dot a b=0):
    spin9Bivector a b*spin9Bivector a b= -(1:Matrix Spin9Index Spin9Index ℝ):=by
  have H:=spin9Clifford_anti a b
  rw [hab,mul_zero,zero_smul] at H
  unfold spin9Bivector
  rw [Matrix.mul_assoc (spin9Clifford a) (spin9Clifford b),←Matrix.mul_assoc (spin9Clifford b),
    eq_neg_of_add_eq_zero_left ((add_comm _ _).trans H),Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc,←Matrix.mul_assoc,
    spin9Clifford_square a,ha,one_smul,Matrix.one_mul,spin9Clifford_square b,hb,one_smul]

def spin9SimpleRotation (a b:Vec (Fin 9)) (t:ℝ):Matrix Spin9Index Spin9Index ℝ:=
  Real.cos t • 1+Real.sin t • spin9Bivector a b

def Spin9StandardInvariant (F:SphereMetric Spin9Index):Prop:=
  ∀ a b:Vec (Fin 9),dot a a=1→dot b b=1→dot a b=0→∀ (t:ℝ) (x y:Vec Spin9Index),
    OnSphere x→Tangent x y→
    F.F ((spin9SimpleRotation a b t).mulVec x) ((spin9SimpleRotation a b t).mulVec y)=F.F x y

end
end HomogeneousRanders
