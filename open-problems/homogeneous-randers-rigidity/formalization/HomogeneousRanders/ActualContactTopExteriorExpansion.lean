import HomogeneousRanders.ActualContactVolumeContraction

/-! Constructive degree-top expansion of a sum of simple two-forms:
the individual even factors commute, their squares vanish, and only
the factorial permutations of all distinct factors survive. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

section Exterior
variable {M : Type*} [AddCommGroup M] [Module ℝ M]

def contactSimplePair (p : M×M) : ContactExterior M :=
  contactExteriorInclusion p.1*contactExteriorInclusion p.2

theorem contactSimplePairSquare (p : M×M) :
    contactSimplePair p*contactSimplePair p=0 := by
  unfold contactSimplePair
  rw [mul_assoc,←mul_assoc (contactExteriorInclusion p.2) (contactExteriorInclusion p.1),
    contactExteriorSwap p.2 p.1,neg_mul,mul_neg,←mul_assoc,←mul_assoc]
  unfold contactExteriorInclusion
  rw [CliffordAlgebra.ι_sq_scalar]
  simp

theorem contactSimplePairCommute (p q : M×M) :
    Commute (contactSimplePair p) (contactSimplePair q) := by
  unfold Commute SemiconjBy contactSimplePair
  rw [←mul_assoc,contactExteriorTwoEvenComm p.1 p.2 q.1,mul_assoc,
    contactExteriorTwoEvenComm p.1 p.2 q.2,←mul_assoc]

def contactPairListSum (l : List (M×M)) : ContactExterior M :=
  (l.map contactSimplePair).sum

def contactPairListProduct (l : List (M×M)) : ContactExterior M :=
  (l.map contactSimplePair).prod

theorem contactPairListCommute (p : M×M) (l : List (M×M)) :
    Commute (contactSimplePair p) (contactPairListSum l) := by
  induction l with
  | nil => simp [contactPairListSum,Commute,SemiconjBy]
  | cons q l ih =>
    change Commute (contactSimplePair p) (contactSimplePair q+contactPairListSum l)
    exact (contactSimplePairCommute p q).add_right ih

theorem contactSquareZeroBinomial {A : Type*} [Ring A]
    (a b : A) (hab : Commute a b) (ha : a*a=0) (k : ℕ) :
    (a+b)^(k+1)=b^(k+1)+(k+1) • (a*b^k) := by
  induction k with
  | zero => simp [add_comm]
  | succ k ih =>
    have ha' : a*b^k*a=0 := by
      rw [mul_assoc,(hab.pow_right k).eq.symm,←mul_assoc,ha,zero_mul]
    have hb' : b^(k+1)*a=a*b^(k+1) := (hab.pow_right (k+1)).eq.symm
    calc
      (a+b)^((k+1)+1)= (b^(k+1)+(k+1) • (a*b^k))*(a+b) := by rw [pow_succ,ih]
      _=b^(k+1)*a+b^(k+1)*b+(k+1) • (a*b^k*a+a*b^k*b) := by
        rw [add_mul,smul_mul_assoc,mul_add,mul_add]
      _=b^((k+1)+1)+((k+1)+1) • (a*b^(k+1)) := by
        rw [hb',ha',zero_add,mul_assoc a (b^k) b,←pow_succ,←pow_succ,succ_nsmul (a*b^(k+1)) (k+1)]
        abel

theorem contactPairListPowAbove (l : List (M×M)) :
    (contactPairListSum l)^(l.length+1)=0 := by
  induction l with
  | nil => simp [contactPairListSum]
  | cons p l ih =>
    change (contactSimplePair p+contactPairListSum l)^(l.length+1+1)=0
    rw [contactSquareZeroBinomial _ _ (contactPairListCommute p l) (contactSimplePairSquare p),
      show contactPairListSum l^(l.length+1+1)=0 by rw [pow_succ,ih,zero_mul],
      ih,mul_zero,smul_zero,add_zero]

theorem contactPairListTopPower (l : List (M×M)) :
    (contactPairListSum l)^l.length=l.length.factorial • contactPairListProduct l := by
  induction l with
  | nil => simp [contactPairListSum,contactPairListProduct]
  | cons p l ih =>
    change (contactSimplePair p+contactPairListSum l)^(l.length+1)=
      (l.length+1).factorial • (contactSimplePair p*contactPairListProduct l)
    rw [contactSquareZeroBinomial _ _ (contactPairListCommute p l) (contactSimplePairSquare p),
      contactPairListPowAbove l,zero_add,ih,mul_smul_comm,Nat.factorial_succ,mul_smul]

theorem contactExteriorTwoTopPower {n : ℕ} (a b : Fin n→M) :
    (contactExteriorTwoSum a b)^n=n.factorial •
      contactPairListProduct (List.ofFn (fun i=>(a i,b i))) := by
  let l := List.ofFn (fun i=>(a i,b i))
  have he : contactPairListSum l=contactExteriorTwoSum a b := by
    unfold contactPairListSum contactExteriorTwoSum l
    rw [List.map_ofFn,Fin.sum_ofFn]
    rfl
  have h := contactPairListTopPower l
  rw [he,List.length_ofFn] at h
  exact h

theorem actualHilbertExteriorTopPowerWhole {n : ℕ}
    (L : LocalL n) (q v : Vec (Fin n)) :
    (actualHilbertExteriorTwo L q v)^n=n.factorial •
      contactPairListProduct (List.ofFn (fun i=>(actualContactDp L q v i,actualContactDq i))) :=
  contactExteriorTwoTopPower _ _

end Exterior
end
end HomogeneousRanders
