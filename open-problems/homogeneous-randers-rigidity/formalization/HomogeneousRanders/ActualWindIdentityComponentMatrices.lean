import HomogeneousRanders.ActualComplexCentralizerConnected
import Mathlib.Topology.Order.IntermediateValue

/-! Identity component of the actual matrix wind centralizer.
Zero wind gives precisely SO, while for nonzero wind the whole
centralizer is the connected realification of U. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Topology

def actualOrthogonalMatrixSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {U|Orthogonal U}

theorem actualOrthogonalPairingIff {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) :
    Orthogonal U↔RealPairingMatrix U := by
  constructor
  · intro hU
    refine ⟨?_,actualOrthogonalMatrixDot U hU⟩
    intro y
    exact ⟨U.transpose.mulVec y,by rw [Matrix.mulVec_mulVec,hU.2,Matrix.one_mulVec]⟩
  · intro hU
    let R := navigationWindLinear U
    have h := actualLinearMatrixOrthogonal R hU.2
    have he : actualLinearMatrix R=U := by
      ext i j
      change matrixAct U (localBasis j) i=U i j
      simp [matrixAct,localBasis,mul_ite]
    rwa [he] at h

theorem actualOrthogonalDetSign {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : Orthogonal U) : U.det=1∨U.det= -1 := by
  have h := congrArg Matrix.det hU.1
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at h
  have hp : (U.det-1)*(U.det+1)=0 := by nlinarith
  rcases mul_eq_zero.mp hp with h|h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

theorem actualOrthogonalIdentityComponent {n : ℕ} (hn : 2≤n) :
    connectedComponentIn (actualOrthogonalMatrixSet (n+1)) (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)=
      actualSOMatrixSet (n+1) := by
  let O := actualOrthogonalMatrixSet (n+1)
  let C := connectedComponentIn O (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
  have hOne : (1:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)∈O := ⟨by simp,by simp⟩
  have hOneC : (1:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)∈C := mem_connectedComponentIn hOne
  have hSub : C⊆O := connectedComponentIn_subset O 1
  have hD : Continuous (fun U : Matrix (Fin (n+1)) (Fin (n+1)) ℝ=>U.det) := by
    unfold Matrix.det
    fun_prop
  have hDC := (isPreconnected_connectedComponentIn (F:=O) (x:=1)).image _ hD.continuousOn
  apply Set.Subset.antisymm
  · intro U hU
    have hOrth : Orthogonal U := hSub hU
    refine ⟨(actualOrthogonalPairingIff U).mp hOrth,?_⟩
    rcases actualOrthogonalDetSign U hOrth with h|h
    · exact h
    · have hneg : (-1:ℝ)∈(fun U : Matrix (Fin (n+1)) (Fin (n+1)) ℝ=>U.det) '' C :=
        ⟨U,hU,h⟩
      have hpos : (1:ℝ)∈(fun U : Matrix (Fin (n+1)) (Fin (n+1)) ℝ=>U.det) '' C :=
        ⟨1,hOneC,by simp⟩
      obtain ⟨V,hV,hV0⟩ := hDC.Icc_subset hneg hpos (show (0:ℝ)∈Icc (-1) 1 by norm_num)
      have hsign := actualOrthogonalDetSign V (hSub hV)
      change V.det = 0 at hV0
      rw [hV0] at hsign
      norm_num at hsign
  · exact (actualSOMatrixPathConnected hn).isConnected.2.subset_connectedComponentIn
      (show (1:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)∈actualSOMatrixSet (n+1) from ⟨realPairingMatrix_one,by simp⟩)
      (fun U hU=>(actualOrthogonalPairingIff U).mpr hU.1)

def actualWindCentralizerSet {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ) := {U|Orthogonal U ∧ U*A=A*U}

theorem actualWindZeroIdentityComponent {n : ℕ} (hn : 2≤n) :
    connectedComponentIn (actualWindCentralizerSet (0:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)) 1=
      actualSOMatrixSet (n+1) := by
  have he : actualWindCentralizerSet (0:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)=
      actualOrthogonalMatrixSet (n+1) := by ext U;simp [actualWindCentralizerSet,actualOrthogonalMatrixSet]
  rw [he,actualOrthogonalIdentityComponent hn]

theorem actualWindNonzeroIdentityComponent {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b : ℝ) (hb : 0<b)
    (hA : Skew A) (hLength : ConstantLength A b) :
    connectedComponentIn (actualWindCentralizerSet A) 1=actualWindCentralizerSet A := by
  let J : Matrix (Fin n) (Fin n) ℝ := b⁻¹ • A
  have hJ : Skew J := by
    unfold Skew J
    rw [Matrix.transpose_smul,show A.transpose= -A from hA,smul_neg]
  have hAA : A*A=-(b^2) • (1:Matrix (Fin n) (Fin n) ℝ) := by
    have h := hLength
    change A.transpose*A=(b^2) • (1:Matrix (Fin n) (Fin n) ℝ) at h
    rw [show A.transpose= -A from hA,neg_mul] at h
    have h' := congrArg Neg.neg h
    simpa [neg_smul] using h'
  have hJ2 : J*J= -1 := by
    unfold J
    rw [Matrix.smul_mul,Matrix.mul_smul,hAA,smul_smul,smul_smul]
    have hc : b⁻¹*(b⁻¹*(-(b^2)))= -1 := by field_simp [hb.ne']
    rw [mul_assoc,hc,neg_one_smul]
  have he : actualWindCentralizerSet A=actualOrthogonalComplexCentralizerSet J := by
    ext U
    constructor
    · intro hU
      refine ⟨hU.1,?_⟩
      unfold J
      rw [Matrix.mul_smul,Matrix.smul_mul,hU.2]
    · intro hU
      refine ⟨hU.1,?_⟩
      have h := hU.2
      unfold J at h
      rw [Matrix.mul_smul,Matrix.smul_mul] at h
      exact (smul_right_injective _ (inv_ne_zero hb.ne')) h
  rw [he]
  exact (actualOrthogonalComplexCentralizerPathConnected J hJ hJ2).isConnected.2.connectedComponentIn
    ⟨⟨by simp,by simp⟩,by simp⟩

end
end HomogeneousRanders
