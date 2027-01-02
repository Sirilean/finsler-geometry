import HomogeneousRanders.ActualContactRadialDensity
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-! Constructive contraction identity in the zero-form Clifford
algebra (the exterior algebra). The v4.24 public contraction
formula on a single generator is iterated twice, then summed and
inducted on the power. No generalized Cartan-rule assumption. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators

section Exterior
variable {M : Type*} [AddCommGroup M] [Module ℝ M]

abbrev ContactExterior (M : Type*) [AddCommGroup M] [Module ℝ M] :=
  CliffordAlgebra (0 : QuadraticForm ℝ M)

def contactExteriorInclusion (x : M) : ContactExterior M :=
  CliffordAlgebra.ι (0 : QuadraticForm ℝ M) x

def contactInterior (d : Module.Dual ℝ M) :
    ContactExterior M→ₗ[ℝ]ContactExterior M :=
  CliffordAlgebra.contractLeft (Q:=(0:QuadraticForm ℝ M)) d

theorem contactExteriorSwap (a b : M) :
    contactExteriorInclusion a*contactExteriorInclusion b=
      -(contactExteriorInclusion b*contactExteriorInclusion a) := by
  unfold contactExteriorInclusion
  exact CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (by simp [QuadraticMap.IsOrtho])

theorem contactExteriorTwoEvenComm (a b c : M) :
    (contactExteriorInclusion a*contactExteriorInclusion b)*contactExteriorInclusion c=
      contactExteriorInclusion c*(contactExteriorInclusion a*contactExteriorInclusion b) := by
  calc
    _=contactExteriorInclusion a*(contactExteriorInclusion b*contactExteriorInclusion c) := mul_assoc _ _ _
    _=-(contactExteriorInclusion a*(contactExteriorInclusion c*contactExteriorInclusion b)) := by
      rw [contactExteriorSwap b c,mul_neg]
    _=contactExteriorInclusion c*(contactExteriorInclusion a*contactExteriorInclusion b) := by
      rw [←mul_assoc,contactExteriorSwap a c,neg_mul,neg_neg,mul_assoc]

theorem contactInteriorTwoMul (d : Module.Dual ℝ M) (a b : M)
    (x : ContactExterior M) (hb : d b=0) :
    contactInterior d ((contactExteriorInclusion a*contactExteriorInclusion b)*x)=
      (d a • contactExteriorInclusion b)*x+
        (contactExteriorInclusion a*contactExteriorInclusion b)*contactInterior d x := by
  unfold contactInterior contactExteriorInclusion
  rw [mul_assoc,CliffordAlgebra.contractLeft_ι_mul,
    CliffordAlgebra.contractLeft_ι_mul,hb,zero_smul,zero_sub,mul_neg,sub_neg_eq_add,
    smul_mul_assoc,mul_assoc]

def contactExteriorTwoSum {ι : Type*} [Fintype ι]
    (a b : ι→M) : ContactExterior M :=
  ∑ i,contactExteriorInclusion (a i)*contactExteriorInclusion (b i)

def contactExteriorOneSum {ι : Type*} [Fintype ι]
    (d : Module.Dual ℝ M) (a b : ι→M) : ContactExterior M :=
  ∑ i,d (a i) • contactExteriorInclusion (b i)

theorem contactExteriorTwoOneComm {ι : Type*} [Fintype ι]
    (d : Module.Dual ℝ M) (a b : ι→M) :
    contactExteriorTwoSum a b*contactExteriorOneSum d a b=
      contactExteriorOneSum d a b*contactExteriorTwoSum a b := by
  unfold contactExteriorTwoSum contactExteriorOneSum
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_smul_comm,smul_mul_assoc,contactExteriorTwoEvenComm]

theorem contactInteriorTwoSumMul {ι : Type*} [Fintype ι]
    (d : Module.Dual ℝ M) (a b : ι→M) (h : ∀ i,d (b i)=0)
    (x : ContactExterior M) :
    contactInterior d (contactExteriorTwoSum a b*x)=
      contactExteriorOneSum d a b*x+contactExteriorTwoSum a b*contactInterior d x := by
  unfold contactExteriorTwoSum contactExteriorOneSum
  simp only [Finset.sum_mul,map_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact contactInteriorTwoMul d (a i) (b i) x (h i)

theorem contactInteriorTwoPower {ι : Type*} [Fintype ι]
    (d : Module.Dual ℝ M) (a b : ι→M) (h : ∀ i,d (b i)=0) (k : ℕ) :
    contactInterior d ((contactExteriorTwoSum a b)^(k+1))=
      ((k+1:ℕ):ℝ) • (contactExteriorOneSum d a b*(contactExteriorTwoSum a b)^k) := by
  let ω := contactExteriorTwoSum a b
  let α := contactExteriorOneSum d a b
  have hcomm : ω*α=α*ω := contactExteriorTwoOneComm d a b
  induction k with
  | zero =>
    simp only [zero_add,pow_one,pow_zero,Nat.cast_one,one_smul,mul_one]
    have he := contactInteriorTwoSumMul d a b h (1:ContactExterior M)
    simpa [contactInterior] using he
  | succ k ih =>
    rw [show (contactExteriorTwoSum a b)^((k+1)+1)=
      (contactExteriorTwoSum a b)*(contactExteriorTwoSum a b)^(k+1) by rw [pow_succ'] ]
    rw [contactInteriorTwoSumMul d a b h,ih]
    change α*ω^(k+1)+ω*(((k+1:ℕ):ℝ) • (α*ω^k))=
      ((k+1+1:ℕ):ℝ) • (α*ω^(k+1))
    rw [mul_smul_comm,←mul_assoc,hcomm,mul_assoc,←pow_succ',Nat.cast_add,Nat.cast_one,
      add_smul,one_smul,add_comm]
    simp only [Nat.cast_add,Nat.cast_one,add_smul,one_smul]

end Exterior

end
end HomogeneousRanders
