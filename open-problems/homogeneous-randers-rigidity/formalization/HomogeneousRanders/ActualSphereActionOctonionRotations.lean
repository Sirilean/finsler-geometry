import HomogeneousRanders.ActualSphereActionSOIsotropy

/-! Explicit compensated rotations in the standard octonion model.
Each acts on exactly two disjoint coordinate planes and fixes the
real axis; its integer coefficient identities preserve the genuine
octonion multiplication tensor. The quadratic relation c²+s²=1 is
the only scalar relation used. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped Matrix BigOperators

abbrev OIndex:=Fin 8

def octMulInt (i j k:OIndex):ℤ:=
  if h:i=0 then if j=k then 1 else 0
  else let a:Fin 7:=⟨i.val-1,by omega⟩
       if spin9JPerm a j=k then spin9JSign a j else 0

def octMul (x y:Vec OIndex):Vec OIndex:=
  fun k=>∑ i,∑ j,(octMulInt i j k:ℝ)*x i*y j

/-- The ten coordinate-plane patterns needed by the two exact
elimination algorithms. Row (i,j,a,b) gives the two planes;
sign changes the orientation of the compensated second plane. -/
def octPlaneTable:Fin 10→Fin 4→OIndex:=
  ![![1,2,4,7],![1,4,3,6],![1,3,5,7],![1,6,3,4],![1,5,2,6],![1,7,2,4],
    ![2,3,4,5],![4,5,6,7],![2,5,3,4],![2,7,3,6]]

def octPlaneSign:Fin 10→ℤ:=![-1,-1,1,1,-1,-1,-1,1,-1,1]

def octPlaneP (r:Fin 10):Matrix OIndex OIndex ℤ:=
  fun i j=>if i=j ∧ ∃ k:Fin 4,octPlaneTable r k=i then 1 else 0

def octPlaneK (r:Fin 10):Matrix OIndex OIndex ℤ:=
  fun i j=>if i=octPlaneTable r 1 ∧ j=octPlaneTable r 0 then 1
    else if i=octPlaneTable r 0 ∧ j=octPlaneTable r 1 then -1
    else if i=octPlaneTable r 3 ∧ j=octPlaneTable r 2 then octPlaneSign r
    else if i=octPlaneTable r 2 ∧ j=octPlaneTable r 3 then -octPlaneSign r
    else 0

def octRotCoeff (r:Fin 10) (d:Fin 3):Matrix OIndex OIndex ℤ:=
  if d=0 then 1-octPlaneP r else if d=1 then octPlaneP r else octPlaneK r

def octRotation (r:Fin 10) (c s:ℝ):Matrix OIndex OIndex ℝ:=
  fun i j=>(octRotCoeff r 0 i j:ℝ)+c*(octRotCoeff r 1 i j:ℝ)+s*(octRotCoeff r 2 i j:ℝ)

def octCoeffProduct (r:Fin 10) (a b:Fin 3) (i j k:OIndex):ℤ:=
  ∑ u,∑ v,octMulInt u v k*octRotCoeff r a u i*octRotCoeff r b v j

def octCoeffOutput (r:Fin 10) (a:Fin 3) (i j k:OIndex):ℤ:=
  ∑ u,octRotCoeff r a k u*octMulInt i j u

/- All three matrices have at most one nonzero entry in each row
and column. For K the same involution works in both directions,
with the sign read at the original matrix entry. -/
private def octMate (r : Fin 10) (a : Fin 3) (i : OIndex) : OIndex :=
  if a ≠ 2 then i else
  if i = octPlaneTable r 0 then octPlaneTable r 1 else
  if i = octPlaneTable r 1 then octPlaneTable r 0 else
  if i = octPlaneTable r 2 then octPlaneTable r 3 else octPlaneTable r 2

set_option maxRecDepth 100000 in
theorem octColumnSupport : ∀ r : Fin 10, ∀ a : Fin 3, ∀ i u : OIndex,
    u ≠ octMate r a i → octRotCoeff r a u i = 0 ∧ octRotCoeff r a i u = 0 := by
  intro r
  fin_cases r <;> decide +kernel

private def octPair (r : Fin 10) (a b : Fin 3) (i j k : OIndex) : ℤ :=
  octMulInt (octMate r a i) (octMate r b j) k *
    octRotCoeff r a (octMate r a i) i * octRotCoeff r b (octMate r b j) j

private def octResult (r : Fin 10) (a : Fin 3) (i j k : OIndex) : ℤ :=
  octRotCoeff r a k (octMate r a k) * octMulInt i j (octMate r a k)

theorem octPairEq (r : Fin 10) (a b : Fin 3) (i j k : OIndex) :
    octCoeffProduct r a b i j k = octPair r a b i j k := by
  unfold octCoeffProduct
  rw [Finset.sum_eq_single (octMate r a i)]
  · rw [Finset.sum_eq_single (octMate r b j)]
    · rfl
    · intro v _ hv
      rw [(octColumnSupport r b j v hv).1,mul_zero]
    · simp
  · intro u _ hu
    simp [(octColumnSupport r a i u hu).1]
  · simp

theorem octResultEq (r : Fin 10) (a : Fin 3) (i j k : OIndex) :
    octCoeffOutput r a i j k = octResult r a i j k := by
  unfold octCoeffOutput
  rw [Finset.sum_eq_single (octMate r a k)]
  · rfl
  · intro u _ hu
    rw [(octColumnSupport r a k u hu).2,zero_mul]
  · simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem oct_rotation_coefficients:
    ∀ r:Fin 10,∀ i j k:OIndex,
      octCoeffProduct r 0 0 i j k+octCoeffProduct r 1 1 i j k=octCoeffOutput r 0 i j k ∧
      octCoeffProduct r 0 1 i j k+octCoeffProduct r 1 0 i j k=octCoeffOutput r 1 i j k ∧
      octCoeffProduct r 0 2 i j k+octCoeffProduct r 2 0 i j k=octCoeffOutput r 2 i j k ∧
      octCoeffProduct r 2 2 i j k=octCoeffProduct r 1 1 i j k ∧
      octCoeffProduct r 1 2 i j k+octCoeffProduct r 2 1 i j k=0:=by
  simp only [octPairEq, octResultEq]
  intro r i
  fin_cases r <;> fin_cases i <;> decide +kernel

theorem oct_rotation_tensor (r:Fin 10) (c s:ℝ) (h:c^2+s^2=1) (i j k:OIndex):
    ∑ u,∑ v,(octMulInt u v k:ℝ)*octRotation r c s u i*octRotation r c s v j=
      ∑ u,octRotation r c s k u*(octMulInt i j u:ℝ):=by
  obtain ⟨h0,h1,h2,h3,h4⟩:=oct_rotation_coefficients r i j k
  have H0:(((octCoeffProduct r 0 0 i j k+octCoeffProduct r 1 1 i j k:ℤ):ℝ))=(octCoeffOutput r 0 i j k:ℝ):=by exact_mod_cast h0
  have H1:(((octCoeffProduct r 0 1 i j k+octCoeffProduct r 1 0 i j k:ℤ):ℝ))=(octCoeffOutput r 1 i j k:ℝ):=by exact_mod_cast h1
  have H2:(((octCoeffProduct r 0 2 i j k+octCoeffProduct r 2 0 i j k:ℤ):ℝ))=(octCoeffOutput r 2 i j k:ℝ):=by exact_mod_cast h2
  have H3:(octCoeffProduct r 2 2 i j k:ℝ)=(octCoeffProduct r 1 1 i j k:ℝ):=by exact_mod_cast h3
  have H4:(((octCoeffProduct r 1 2 i j k+octCoeffProduct r 2 1 i j k:ℤ):ℝ))=0:=by exact_mod_cast h4
  push_cast at H0 H1 H2 H3 H4
  let P := fun a b : Fin 3 => (octCoeffProduct r a b i j k : ℝ)
  let Q := fun a : Fin 3 => (octCoeffOutput r a i j k : ℝ)
  calc
    _ = P 0 0 + c*(P 0 1+P 1 0) + s*(P 0 2+P 2 0) + c^2*P 1 1 +
        s^2*P 2 2 + c*s*(P 1 2+P 2 1) := by
      unfold P octCoeffProduct octRotation
      push_cast
      simp only [Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = Q 0+c*Q 1+s*Q 2 := by
      unfold P Q
      rw [←H0,←H1,←H2,H3,H4]
      linear_combination (octCoeffProduct r 1 1 i j k:ℝ)*h
    _ = _ := by
      unfold Q octCoeffOutput octRotation
      push_cast
      simp only [Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      ring

theorem oct_rotation_automorphism (r:Fin 10) (c s:ℝ) (h:c^2+s^2=1) (x y:Vec OIndex):
    (octRotation r c s).mulVec (octMul x y)=octMul ((octRotation r c s).mulVec x) ((octRotation r c s).mulVec y):=by
  funext k
  unfold octMul Matrix.mulVec dotProduct
  calc
    _=∑ i,∑ j,(∑ u,octRotation r c s k u*(octMulInt i j u:ℝ))*x i*y j:=by
      simp_rw [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i hi;rw [Finset.sum_comm]
      apply Finset.sum_congr rfl;intro j hj;apply Finset.sum_congr rfl;intro u hu;ring
    _=∑ i,∑ j,(∑ u,∑ v,(octMulInt u v k:ℝ)*octRotation r c s u i*octRotation r c s v j)*x i*y j:=by
      simp_rw [oct_rotation_tensor r c s h]
    _=_:=by
      simp only [Finset.sum_mul,Finset.mul_sum]
      have swap (f : OIndex → OIndex → OIndex → ℝ) :
          (∑ j,∑ u,∑ v,f j u v) = ∑ u,∑ v,∑ j,f j u v := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      have sw (i : OIndex) := swap (fun j u v => (octMulInt u v k:ℝ)*octRotation r c s u i*octRotation r c s v j*x i*y j)
      simp_rw [sw]
      rw [Finset.sum_comm (f:=fun i u => ∑ v, ∑ j,
        (octMulInt u v k:ℝ)*octRotation r c s u i*octRotation r c s v j*x i*y j)]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

end
end HomogeneousRanders
