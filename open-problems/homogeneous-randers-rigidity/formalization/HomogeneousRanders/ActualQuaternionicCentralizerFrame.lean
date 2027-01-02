import HomogeneousRanders.ActualNonzeroWindCW
import HomogeneousRanders.Clifford

/-! Real orthogonal quaternionic pairs determine an actual
four-axis frame. Simultaneous orthogonality to all current
axes yields a new unit seed whenever their number is below
dimension. The construction may start with any prescribed
unit seed; complete frames will give transitive centralizers. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators
variable {n k : ℕ}

def actualQAxisMatrix (J K : CWMatrix n) (i : Fin 4) : CWMatrix n :=
  ![1,J,K,J*K] i

theorem actualQAxisSkewData (J K : CWMatrix n)
    (hJ : Skew J) (hK : Skew K) (hJ2 : J*J= -1) (hK2 : K*K= -1)
    (hJK : J*K= -(K*J)) :
    Skew (J*K) ∧ (J*K)*(J*K)= -1 ∧ K*J= -(J*K) := by
  have hKJ : K*J= -(J*K) := by
    have h := congrArg Neg.neg hJK
    simpa using h.symm
  refine ⟨?_,thirdImaginarySquare J K hJ2 hK2 hKJ,hKJ⟩
  unfold Skew at *
  rw [Matrix.transpose_mul,hJ,hK,neg_mul_neg,hKJ]

theorem actualQAxisOrthogonal (J K : CWMatrix n)
    (hJ : Skew J) (hK : Skew K) (hJ2 : J*J= -1) (hK2 : K*K= -1)
    (hJK : J*K= -(K*J)) (i : Fin 4) : Orthogonal (actualQAxisMatrix J K i) := by
  have hL := actualQAxisSkewData J K hJ hK hJ2 hK2 hJK
  have horth (A : CWMatrix n) (hA : Skew A) (hA2 : A*A= -1) : Orthogonal A := by
    unfold Orthogonal
    rw [show A.transpose= -A from hA,neg_mul,mul_neg,hA2,neg_neg]
    exact ⟨rfl,rfl⟩
  fin_cases i
  · simp [actualQAxisMatrix,Orthogonal]
  · exact horth J hJ hJ2
  · exact horth K hK hK2
  · exact horth (J*K) hL.1 hL.2.1

theorem actualQAxisTransposeProduct (J K : CWMatrix n)
    (hJ : Skew J) (hK : Skew K) (hJ2 : J*J= -1) (hK2 : K*K= -1)
    (hJK : J*K= -(K*J)) (i j : Fin 4) :
    ∃ l : Fin 4,∃ s : ℝ,s*s=1 ∧
      (actualQAxisMatrix J K i).transpose*actualQAxisMatrix J K j=s • actualQAxisMatrix J K l := by
  have hL := actualQAxisSkewData J K hJ hK hJ2 hK2 hJK
  have hLJ : (J*K)*J=K := by
    rw [thirdAnticommutesLeft J K hL.2.2,←mul_assoc,hJ2,neg_mul,one_mul,neg_neg]
  have hJL : J*(J*K)= -K := by rw [←mul_assoc,hJ2,neg_mul,one_mul]
  have hLK : (J*K)*K= -J := by rw [mul_assoc,hK2,mul_neg,mul_one]
  have hKL : K*(J*K)=J := by rw [thirdAnticommutesRight J K hL.2.2,hLK,neg_neg]
  fin_cases i <;> fin_cases j
  · exact ⟨0,1,by norm_num,by simp [actualQAxisMatrix]⟩
  · exact ⟨1,1,by norm_num,by simp [actualQAxisMatrix]⟩
  · exact ⟨2,1,by norm_num,by simp [actualQAxisMatrix]⟩
  · exact ⟨3,1,by norm_num,by simp [actualQAxisMatrix]⟩
  · exact ⟨1,-1,by norm_num,by change J.transpose * (1:CWMatrix n) = _; rw [show J.transpose = -J from hJ,neg_mul]; simp [actualQAxisMatrix]⟩
  · exact ⟨0,1,by norm_num,by change J.transpose * J = _; rw [show J.transpose = -J from hJ,neg_mul,hJ2]; simp [actualQAxisMatrix]⟩
  · exact ⟨3,-1,by norm_num,by change J.transpose * K = _; rw [show J.transpose = -J from hJ,neg_mul]; simp [actualQAxisMatrix]⟩
  · exact ⟨2,1,by norm_num,by change J.transpose * (J*K) = _; rw [show J.transpose = -J from hJ,neg_mul,hJL]; simp [actualQAxisMatrix]⟩
  · exact ⟨2,-1,by norm_num,by change K.transpose * (1:CWMatrix n) = _; rw [show K.transpose = -K from hK,neg_mul]; simp [actualQAxisMatrix]⟩
  · exact ⟨3,1,by norm_num,by change K.transpose * J = _; rw [show K.transpose = -K from hK,neg_mul,hL.2.2]; simp [actualQAxisMatrix]⟩
  · exact ⟨0,1,by norm_num,by change K.transpose * K = _; rw [show K.transpose = -K from hK,neg_mul,hK2]; simp [actualQAxisMatrix]⟩
  · exact ⟨1,-1,by norm_num,by change K.transpose * (J*K) = _; rw [show K.transpose = -K from hK,neg_mul,hKL]; simp [actualQAxisMatrix]⟩
  · exact ⟨3,-1,by norm_num,by change (J*K).transpose * (1:CWMatrix n) = _; rw [show (J*K).transpose = -(J*K) from hL.1,neg_mul]; simp [actualQAxisMatrix]⟩
  · exact ⟨2,-1,by norm_num,by change (J*K).transpose * J = _; rw [show (J*K).transpose = -(J*K) from hL.1,neg_mul,hLJ]; simp [actualQAxisMatrix]⟩
  · exact ⟨1,1,by norm_num,by change (J*K).transpose * K = _; rw [show (J*K).transpose = -(J*K) from hL.1,neg_mul,hLK]; simp [actualQAxisMatrix]⟩
  · exact ⟨0,1,by norm_num,by change (J*K).transpose * (J*K) = _; rw [show (J*K).transpose = -(J*K) from hL.1,neg_mul,hL.2.1]; simp [actualQAxisMatrix]⟩

theorem actualQAxisPair (J K : CWMatrix n)
    (hJ : Skew J) (hK : Skew K) (hJ2 : J*J= -1) (hK2 : K*K= -1)
    (hJK : J*K= -(K*J)) (x : Vec (Fin (n+1))) (hx : OnSphere x) (i j : Fin 4) :
    dot (ambientAct (actualQAxisMatrix J K i) x) (ambientAct (actualQAxisMatrix J K j) x)=
      (if i=j then 1 else 0) := by
  have hL := actualQAxisSkewData J K hJ hK hJ2 hK2 hJK
  have hxi : dot x (ambientAct J x)=0 := actualNavigationWindTangent J hJ x
  have hxj : dot x (ambientAct K x)=0 := actualNavigationWindTangent K hK x
  have hxk : dot x (ambientAct (J*K) x)=0 := actualNavigationWindTangent (J*K) hL.1 x
  have hLJ : (J*K)*J=K := by
    rw [thirdAnticommutesLeft J K hL.2.2,←mul_assoc,hJ2,neg_mul,one_mul,neg_neg]
  have hJL : J*(J*K)= -K := by rw [←mul_assoc,hJ2,neg_mul,one_mul]
  have hLK : (J*K)*K= -J := by rw [mul_assoc,hK2,mul_neg,mul_one]
  have hKL : K*(J*K)=J := by rw [thirdAnticommutesRight J K hL.2.2,hLK,neg_neg]
  have hm (M N : CWMatrix n) : ambientAct M (ambientAct N x) = ambientAct (M*N) x := (matrixActMulActual _ _ _).symm
  rw [navigationWindDotTranspose,hm]
  have hneg (P : CWMatrix n) : dot x (ambientAct (-P) x) = -dot x (ambientAct P x) := by
    rw [←neg_one_smul ℝ P,show ambientAct ((-1 : ℝ) • P) x = (-1 : ℝ) • ambientAct P x from matrixActSmulActual _ _ _,dotSmulRight,neg_one_mul]
  have hid : dot x (ambientAct (1:CWMatrix n) x)=1 := by
    rw [show ambientAct (1:CWMatrix n) x=x from matrixActOne x];exact hx
  have tj : J.transpose= -J := hJ
  have tk : K.transpose= -K := hK
  have tl : (J*K).transpose= -(J*K) := hL.1
  fin_cases i <;> fin_cases j
  · change dot x (ambientAct ((1:CWMatrix n).transpose * (1:CWMatrix n)) x) = 1
    rw [Matrix.transpose_one,one_mul,hid]
  · change dot x (ambientAct ((1:CWMatrix n).transpose * J) x) = 0
    rw [Matrix.transpose_one,one_mul,hxi]
  · change dot x (ambientAct ((1:CWMatrix n).transpose * K) x) = 0
    rw [Matrix.transpose_one,one_mul,hxj]
  · change dot x (ambientAct ((1:CWMatrix n).transpose * (J*K)) x) = 0
    rw [Matrix.transpose_one,one_mul,hxk]
  · change dot x (ambientAct (J.transpose * (1:CWMatrix n)) x) = 0
    rw [tj,neg_mul,mul_one,hneg,hxi,neg_zero]
  · change dot x (ambientAct (J.transpose * J) x) = 1
    rw [tj,neg_mul,hJ2,neg_neg,hid]
  · change dot x (ambientAct (J.transpose * K) x) = 0
    rw [tj,neg_mul,hneg,hxk,neg_zero]
  · change dot x (ambientAct (J.transpose * (J*K)) x) = 0
    rw [tj,neg_mul,hJL,neg_neg,hxj]
  · change dot x (ambientAct (K.transpose * (1:CWMatrix n)) x) = 0
    rw [tk,neg_mul,mul_one,hneg,hxj,neg_zero]
  · change dot x (ambientAct (K.transpose * J) x) = 0
    rw [tk,neg_mul,hL.2.2,neg_neg,hxk]
  · change dot x (ambientAct (K.transpose * K) x) = 1
    rw [tk,neg_mul,hK2,neg_neg,hid]
  · change dot x (ambientAct (K.transpose * (J*K)) x) = 0
    rw [tk,neg_mul,hKL,hneg,hxi,neg_zero]
  · change dot x (ambientAct ((J*K).transpose * (1:CWMatrix n)) x) = 0
    rw [tl,neg_mul,mul_one,hneg,hxk,neg_zero]
  · change dot x (ambientAct ((J*K).transpose * J) x) = 0
    rw [tl,neg_mul,hLJ,hneg,hxj,neg_zero]
  · change dot x (ambientAct ((J*K).transpose * K) x) = 0
    rw [tl,neg_mul,hLK,neg_neg,hxi]
  · change dot x (ambientAct ((J*K).transpose * (J*K)) x) = 1
    rw [tl,neg_mul,hL.2.1,neg_neg,hid]

def actualQuaternionicFrame (J K : CWMatrix n) (k : ℕ) : Type :=
  {e : Fin k→Vec (Fin (n+1)) //
    ∀ i j : Fin k,∀ a b : Fin 4,
      dot (ambientAct (actualQAxisMatrix J K a) (e i))
        (ambientAct (actualQAxisMatrix J K b) (e j))=
        if i=j ∧ a=b then 1 else 0}

def actualQuaternionicFrameAnalysis (J K : CWMatrix n)
    (e : Fin k→Vec (Fin (n+1))) :
    Vec (Fin (n+1))→ₗ[ℝ]Vec (Fin k×Fin 4) where
  toFun x := fun i=>dot (ambientAct (actualQAxisMatrix J K i.2) (e i.1)) x
  map_add' := by intro x y;funext i;simp [dotAddRight]
  map_smul' := by intro r x;funext i;simp [dotSmulRight]

theorem actualQuaternionicFrameNewSeed (J K : CWMatrix n)
    (e : Fin k→Vec (Fin (n+1))) (hk : 4*k<n+1) :
    ∃ u,dot u u=1 ∧ ∀ i : Fin k,∀ a : Fin 4,
      dot (ambientAct (actualQAxisMatrix J K a) (e i)) u=0 := by
  let L := actualQuaternionicFrameAnalysis J K e
  have hni : ¬Function.Injective L := by
    intro h
    have hdim := LinearMap.finrank_le_finrank_of_injective h
    simp [Module.finrank_fintype_fun_eq_card,Fintype.card_prod] at hdim
    omega
  change ¬∀ ⦃x y : Vec (Fin (n+1))⦄,L x=L y→x=y at hni
  push_neg at hni
  obtain ⟨x,y,hxy,hne⟩ := hni
  let w := x-y
  have hwn : w≠0 := sub_ne_zero.mpr hne
  have hw : L w=0 := by rw [map_sub,hxy,sub_self]
  let u := (roundLength w)⁻¹ • w
  have hu : L u=0 := by rw [map_smul,hw,smul_zero]
  refine ⟨u,normalizedRoundDirection w hwn,?_⟩
  intro i a
  exact congrFun hu (i,a)

theorem actualQuaternionicFrameExtend (J K : CWMatrix n)
    (hJ : Skew J) (hK : Skew K) (hJ2 : J*J= -1) (hK2 : K*K= -1)
    (hJK : J*K= -(K*J)) (e : actualQuaternionicFrame J K k) (hk : 4*k<n+1) :
    ∃ f : actualQuaternionicFrame J K (k+1),∀ i,f.val i.castSucc=e.val i := by
  obtain ⟨u,hu,he⟩ := actualQuaternionicFrameNewSeed J K e.val hk
  let f : Fin (k+1)→Vec (Fin (n+1)) := Fin.snoc e.val u
  have hcross (i : Fin k) (a b : Fin 4) :
      dot (ambientAct (actualQAxisMatrix J K a) (e.val i))
        (ambientAct (actualQAxisMatrix J K b) u)=0 := by
    rw [dotComm,navigationWindDotTranspose]
    have hm (M N : CWMatrix n) : ambientAct M (ambientAct N (e.val i)) = ambientAct (M*N) (e.val i) := (matrixActMulActual _ _ _).symm
    rw [hm,dotComm]
    obtain ⟨l,s,hs,h⟩ := actualQAxisTransposeProduct J K hJ hK hJ2 hK2 hJK b a
    rw [h,show ambientAct (s • actualQAxisMatrix J K l) (e.val i) = s • ambientAct (actualQAxisMatrix J K l) (e.val i) from matrixActSmulActual _ _ _,dotSmulLeft,he i l,mul_zero]
  refine ⟨⟨f,?_⟩,fun i=>by simp [f]⟩
  intro i j a b
  refine Fin.lastCases ?_ (fun i=>?_) i <;> refine Fin.lastCases ?_ (fun j=>?_) j
  · simpa [f] using actualQAxisPair J K hJ hK hJ2 hK2 hJK u hu a b
  · have h := hcross j b a
    rw [dotComm] at h
    simpa [f, Ne.symm (Fin.castSucc_ne_last j)] using h
  · simpa [f] using hcross i a b
  · simpa [f] using e.property i j a b

end
end HomogeneousRanders
