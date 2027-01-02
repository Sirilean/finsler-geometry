import HomogeneousRanders.ActualNavigationParameterUnique
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Construct real orthonormal pairs for a true orthogonal complex
structure. At each step the simultaneous orthogonality equations
are fewer than the ambient dimension, so an actual nonzero
kernel vector extends the frame by itself and its J-image.
No Lie classification or choice of a preset complex basis. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators
variable {n k : ℕ}

theorem actualOrthogonalComplexEven : OrthogonalComplexEvenGoal := by
  intro n J hJ hJ2
  have hd := congrArg Matrix.det hJ2
  rw [Matrix.det_mul,Matrix.det_neg,Fintype.card_fin,Matrix.det_one,mul_one] at hd
  by_contra hn
  have hodd : Odd n := Nat.not_even_iff_odd.mp hn
  have ho : (-1:ℝ)^n= -1 := by
    obtain ⟨r,hr⟩ := hodd
    rw [hr,pow_add,pow_mul]
    norm_num
  rw [ho] at hd
  nlinarith [sq_nonneg J.det]

theorem actualComplexMatrixDot (J : Matrix (Fin n) (Fin n) ℝ)
    (hJ : Skew J) (hJ2 : J*J= -1) :
    ∀ u v,dot (ambientAct J u) (ambientAct J v)=dot u v := by
  intro u v
  have h : J.transpose*J=1 := by
    rw [show J.transpose= -J from hJ,neg_mul,hJ2,neg_neg]
  rw [navigationWindDotTranspose]
  change dot u (matrixAct J.transpose (matrixAct J v))=_
  rw [←matrixActMulActual,h,matrixActOne]

def actualComplexPairFrame (J : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : Type :=
  {e : Fin k→Vec (Fin n) //
    (∀ i j,dot (e i) (e j)=if i=j then 1 else 0) ∧
    (∀ i j,dot (e i) (ambientAct J (e j))=0)}

def actualComplexFrameAnalysis (J : Matrix (Fin n) (Fin n) ℝ)
    (e : Fin k→Vec (Fin n)) : Vec (Fin n)→ₗ[ℝ](Vec (Fin k)×Vec (Fin k)) where
  toFun x := (fun i=>dot (e i) x,fun i=>dot (ambientAct J (e i)) x)
  map_add' := by
    intro u v
    apply Prod.ext <;> funext i <;> simp [dotAddRight]
  map_smul' := by
    intro a u
    apply Prod.ext <;> funext i <;> simp [dotSmulRight]

theorem actualComplexFrameNewDirection (J : Matrix (Fin n) (Fin n) ℝ)
    (e : Fin k→Vec (Fin n)) (hk : 2*k<n) :
    ∃ u : Vec (Fin n),dot u u=1 ∧
      (∀ i,dot (e i) u=0) ∧ (∀ i,dot (ambientAct J (e i)) u=0) := by
  let L := actualComplexFrameAnalysis J e
  have hni : ¬Function.Injective L := by
    intro hi
    have hh := LinearMap.finrank_le_finrank_of_injective hi
    simp [Module.finrank_prod,Module.finrank_fintype_fun_eq_card] at hh
    omega
  change ¬∀ ⦃x y : Vec (Fin n)⦄,L x=L y→x=y at hni
  push_neg at hni
  obtain ⟨x,y,hxy,hne⟩ := hni
  let w := x-y
  have hwn : w≠0 := sub_ne_zero.mpr hne
  have hw : L w=0 := by rw [map_sub,hxy,sub_self]
  let r := roundLength w
  let u := r⁻¹ • w
  have hu : L u=0 := by rw [map_smul,hw,smul_zero]
  refine ⟨u,normalizedRoundDirection w hwn,?_,?_⟩
  · intro i
    exact congrFun (congrArg Prod.fst hu) i
  · intro i
    exact congrFun (congrArg Prod.snd hu) i

theorem actualComplexFrameExists (J : Matrix (Fin n) (Fin n) ℝ) (hJ : Skew J)
    (hJ2 : J*J= -1) (k : ℕ) (hk : 2*k≤n) :
    Nonempty (actualComplexPairFrame J k) := by
  induction k with
  | zero =>
    refine ⟨⟨fun i=>Fin.elim0 i,?_,?_⟩⟩ <;> intro i j <;> exact Fin.elim0 i
  | succ k ih =>
    obtain ⟨e⟩ := ih (by omega)
    obtain ⟨v,hv,hev,hJv⟩ := actualComplexFrameNewDirection J e.val (by omega)
    let u := ambientAct J v
    have hu : dot u u=1 := (actualComplexMatrixDot J hJ hJ2 v v).trans hv
    have heu (i : Fin k) : dot (e.val i) u=0 := by
      have h := navigationWindSkewPairing J hJ (e.val i) v
      rw [hJv i] at h
      unfold u;linarith
    have hJu (i : Fin k) : dot (ambientAct J (e.val i)) u=0 :=
      (actualComplexMatrixDot J hJ hJ2 (e.val i) v).trans (hev i)
    let f : Fin (k+1)→Vec (Fin n) := Fin.snoc e.val u
    refine ⟨⟨f,?_,?_⟩⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i=>?_) i <;> refine Fin.lastCases ?_ (fun j=>?_) j
      · simpa [f] using hu
      · have h := heu j
        rw [dotComm] at h
        simpa [f,Ne.symm (Fin.castSucc_ne_last j)] using h
      · simpa [f] using heu i
      · simpa [f] using e.property.1 i j
    · intro i j
      refine Fin.lastCases ?_ (fun i=>?_) i <;> refine Fin.lastCases ?_ (fun j=>?_) j
      · have h := actualNavigationWindTangent J hJ u
        simpa [f,Tangent] using h
      · have h := hJu j
        rw [dotComm] at h
        simpa [f] using h
      · have h := navigationWindSkewPairing J hJ (e.val i) u
        rw [hJu i] at h
        have he : dot (e.val i) (ambientAct J u)=0 := by linarith
        simpa [f] using he
      · simpa [f] using e.property.2 i j

def actualComplexFrameSynthesis (J : Matrix (Fin n) (Fin n) ℝ)
    (e : Fin k→Vec (Fin n)) :
    (Vec (Fin k)×Vec (Fin k))→ₗ[ℝ]Vec (Fin n) where
  toFun a := (∑ i,a.1 i • e i)+(∑ i,a.2 i • ambientAct J (e i))
  map_add' := by
    intro a b
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_smul,Finset.sum_add_distrib]
    abel
  map_smul' := by
    intro a b
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,smul_add,Finset.smul_sum,smul_smul,RingHom.id_apply]

theorem actualDotFiniteSumLeft {ι : Type*} [Fintype ι] (a : Fin k→Vec ι) (y : Vec ι) :
    dot (∑ i,a i) y=∑ i,dot (a i) y := by
  rw [←dotCLM_apply,map_sum]
  simp only [dotCLM_apply]

theorem actualDotFiniteSumRight {ι : Type*} [Fintype ι] (a : Fin k→Vec ι) (y : Vec ι) :
    dot y (∑ i,a i)=∑ i,dot y (a i) := by
  rw [dotComm,actualDotFiniteSumLeft]
  apply Finset.sum_congr rfl
  intro i _
  exact dotComm _ _

theorem actualComplexFrameAnalysisSynthesis (J : Matrix (Fin n) (Fin n) ℝ)
    (hJ : Skew J) (hJ2 : J*J= -1) (e : actualComplexPairFrame J k)
    (a : Vec (Fin k)×Vec (Fin k)) :
    actualComplexFrameAnalysis J e.val (actualComplexFrameSynthesis J e.val a)=a := by
  apply Prod.ext <;> funext j
  · change dot (e.val j) ((∑ i,a.1 i • e.val i)+(∑ i,a.2 i • ambientAct J (e.val i)))=a.1 j
    rw [dotAddRight,actualDotFiniteSumRight,actualDotFiniteSumRight]
    simp only [dotSmulRight,e.property.1,e.property.2,mul_zero,Finset.sum_const_zero,add_zero]
    simp [mul_ite]
  · change dot (ambientAct J (e.val j)) ((∑ i,a.1 i • e.val i)+(∑ i,a.2 i • ambientAct J (e.val i)))=a.2 j
    rw [dotAddRight,actualDotFiniteSumRight,actualDotFiniteSumRight]
    have hcross (i : Fin k) : dot (ambientAct J (e.val j)) (e.val i)=0 := by
      rw [dotComm,e.property.2]
    simp only [dotSmulRight,hcross,actualComplexMatrixDot J hJ hJ2,e.property.1,mul_zero,Finset.sum_const_zero,zero_add]
    simp [mul_ite]

theorem actualComplexFrameAnalysisInjective (J : Matrix (Fin n) (Fin n) ℝ)
    (hJ : Skew J) (hJ2 : J*J= -1) (e : actualComplexPairFrame J k)
    (hn : n=2*k) : Function.Injective (actualComplexFrameAnalysis J e.val) := by
  have hs : Function.Surjective (actualComplexFrameAnalysis J e.val) :=
    fun a=>⟨actualComplexFrameSynthesis J e.val a,actualComplexFrameAnalysisSynthesis J hJ hJ2 e a⟩
  have hdim : Module.finrank ℝ (Vec (Fin n))=Module.finrank ℝ (Vec (Fin k)×Vec (Fin k)) := by
    simp [Module.finrank_prod,Module.finrank_fintype_fun_eq_card]
    omega
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hs

theorem actualComplexFrameSynthesisAnalysis (J : Matrix (Fin n) (Fin n) ℝ)
    (hJ : Skew J) (hJ2 : J*J= -1) (e : actualComplexPairFrame J k)
    (hn : n=2*k) (x : Vec (Fin n)) :
    actualComplexFrameSynthesis J e.val (actualComplexFrameAnalysis J e.val x)=x :=
  actualComplexFrameAnalysisInjective J hJ hJ2 e hn
    (actualComplexFrameAnalysisSynthesis J hJ hJ2 e _)

theorem actualComplexFrameDotAnalysis (J : Matrix (Fin n) (Fin n) ℝ)
    (hJ : Skew J) (hJ2 : J*J= -1) (e : actualComplexPairFrame J k)
    (hn : n=2*k) (x y : Vec (Fin n)) :
    dot x y=
      dot (actualComplexFrameAnalysis J e.val x).1 (actualComplexFrameAnalysis J e.val y).1+
      dot (actualComplexFrameAnalysis J e.val x).2 (actualComplexFrameAnalysis J e.val y).2 := by
  conv_lhs => rw [←actualComplexFrameSynthesisAnalysis J hJ hJ2 e hn x]
  change dot ((∑ i,dot (e.val i) x • e.val i)+(∑ i,dot (ambientAct J (e.val i)) x • ambientAct J (e.val i))) y=_
  rw [dotAddLeft,actualDotFiniteSumLeft,actualDotFiniteSumLeft]
  simp only [dotSmulLeft]
  rfl

end
end HomogeneousRanders
