import HomogeneousRanders.ActualRoundCWSpan

/-! The real span of a round CW subgroup is a positive
composition algebra. The skew part has zero, one, or three
orthonormal directions: a fourth would anticommute with J,
K and JK but commuting with JK follows from the first two.
The exact subgroup classification follows by taking its
unit elements. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators
variable {n : ℕ}

theorem cwPairSymm (A B : CWMatrix n) : cwMatrixPair A B=cwMatrixPair B A :=
  dotComm _ _

theorem cwPairAddLeft (A B C : CWMatrix n) :
    cwMatrixPair (A+B) C=cwMatrixPair A C+cwMatrixPair B C := by
  unfold cwMatrixPair;rw [cwMatrixActAdd,dotAddLeft]

theorem cwPairSmulLeft (a : ℝ) (A B : CWMatrix n) :
    cwMatrixPair (a • A) B=a*cwMatrixPair A B := by
  unfold cwMatrixPair;rw [show ambientAct (a • A) (cwBase n) = a • ambientAct A (cwBase n) from matrixActSmulActual a A _,dotSmulLeft]

theorem cwPairSubLeft (A B C : CWMatrix n) :
    cwMatrixPair (A-B) C=cwMatrixPair A C-cwMatrixPair B C := by
  unfold cwMatrixPair;rw [show ambientAct (A-B) (cwBase n) = ambientAct A (cwBase n) - ambientAct B (cwBase n) from matrixActSubActual A B _,dotSubLeft]

theorem cwPairAddRight (A B C : CWMatrix n) :
    cwMatrixPair A (B+C)=cwMatrixPair A B+cwMatrixPair A C := by
  rw [cwPairSymm A (B+C),cwPairAddLeft,cwPairSymm B A,cwPairSymm C A]

theorem cwPairSmulRight (a : ℝ) (A B : CWMatrix n) :
    cwMatrixPair A (a • B)=a*cwMatrixPair A B := by
  rw [cwPairSymm A (a • B),cwPairSmulLeft,cwPairSymm B A]

theorem cwPairOne : cwMatrixPair (1:CWMatrix n) 1=1 := by
  unfold cwMatrixPair
  rw [show ambientAct (1:CWMatrix n) (cwBase n) = cwBase n from matrixActOne _]
  exact cwBaseUnit n

theorem cwPairScalarIdentityInjective {a b : ℝ} (h : a • (1:CWMatrix n)=b • 1) : a=b := by
  have he := congrFun (congrFun h 0) 0
  simpa using he

theorem cwPairOneSkew (A : CWMatrix n) (hA : Skew A) : cwMatrixPair 1 A=0 := by
  unfold cwMatrixPair
  rw [show ambientAct (1:CWMatrix n) (cwBase n) = cwBase n from matrixActOne _]
  exact actualNavigationWindTangent A hA (cwBase n)

theorem cwSkewSub (A B : CWMatrix n) (hA : Skew A) (hB : Skew B) : Skew (A-B) := by
  unfold Skew at *
  rw [Matrix.transpose_sub,hA,hB]
  abel

theorem cwSkewSmul (a : ℝ) (A : CWMatrix n) (hA : Skew A) : Skew (a • A) := by
  unfold Skew at *
  rw [Matrix.transpose_smul,hA,smul_neg]

theorem cwSpanSkewPart (Γ : Set (CWMatrix n)) (hΓ : MatrixSubgroup Γ)
    (hCW : ∀ U∈Γ,∃ s : ℝ,∀ x,OnSphere x→dot x (ambientAct U x)=s)
    (A : CWMatrix n) (hA : A∈cwMatrixSpan Γ) :
    let a := cwMatrixPair 1 A
    let V := A-a • (1:CWMatrix n)
    V∈cwMatrixSpan Γ ∧ Skew V := by
  let a := cwMatrixPair 1 A
  let V := A-a • (1:CWMatrix n)
  have h1 : (1:CWMatrix n)∈cwMatrixSpan Γ := Submodule.subset_span hΓ.1
  have h := cwSpanPairSymmetricProduct Γ hΓ hCW 1 A h1 hA
  rw [Matrix.transpose_one,one_mul,mul_one] at h
  change A+A.transpose=(2*a) • (1:CWMatrix n) at h
  refine ⟨(cwMatrixSpan Γ).sub_mem hA ((cwMatrixSpan Γ).smul_mem _ h1),?_⟩
  unfold Skew; change (A-a • (1:CWMatrix n)).transpose = -(A-a • (1:CWMatrix n))
  rw [Matrix.transpose_sub,Matrix.transpose_smul,Matrix.transpose_one]
  have he : A.transpose=(2*a) • (1:CWMatrix n)-A := by
    rw [←h];abel
  rw [he,show 2*a=a+a by ring,add_smul]
  abel

theorem cwSpanSkewAnti (Γ : Set (CWMatrix n)) (hΓ : MatrixSubgroup Γ)
    (hCW : ∀ U∈Γ,∃ s : ℝ,∀ x,OnSphere x→dot x (ambientAct U x)=s)
    (A B : CWMatrix n) (hA : A∈cwMatrixSpan Γ) (hB : B∈cwMatrixSpan Γ)
    (ha : Skew A) (hb : Skew B) :
    A*B+B*A=(-2*cwMatrixPair A B) • (1:CWMatrix n) := by
  have h := cwSpanPairSymmetricProduct Γ hΓ hCW A B hA hB
  rw [show A.transpose= -A from ha,show B.transpose= -B from hb,neg_mul,neg_mul] at h
  have he := congrArg Neg.neg h
  simpa [neg_add_rev,neg_smul,neg_mul,add_comm] using he

theorem cwSpanSkewSquare (Γ : Set (CWMatrix n)) (hΓ : MatrixSubgroup Γ)
    (hCW : ∀ U∈Γ,∃ s : ℝ,∀ x,OnSphere x→dot x (ambientAct U x)=s)
    (A : CWMatrix n) (hA : A∈cwMatrixSpan Γ) (ha : Skew A) :
    A*A=(-cwMatrixPair A A) • (1:CWMatrix n) := by
  have h := cwSpanSkewAnti Γ hΓ hCW A A hA hA ha ha
  ext i j
  have he := congrFun (congrFun h i) j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at he ⊢
  linarith

theorem cwSpanNormalizeSkew (Γ : Set (CWMatrix n)) (hΓ : MatrixSubgroup Γ)
    (hCW : ∀ U∈Γ,∃ s : ℝ,∀ x,OnSphere x→dot x (ambientAct U x)=s)
    (A : CWMatrix n) (hA : A∈cwMatrixSpan Γ) (ha : Skew A) (hne : A≠0) :
    let r := Real.sqrt (cwMatrixPair A A)
    let J := r⁻¹ • A
    0<r ∧ J∈cwMatrixSpan Γ ∧ Skew J ∧ J*J= -1 ∧ cwMatrixPair J J=1 := by
  let r := Real.sqrt (cwMatrixPair A A)
  let J := r⁻¹ • A
  have hp := cwSpanPairPositive Γ hΓ hCW A hA hne
  have hr : 0<r := Real.sqrt_pos.2 hp
  have hs : r^2=cwMatrixPair A A := Real.sq_sqrt hp.le
  have hJJ : cwMatrixPair J J=1 := by
    unfold J
    rw [cwPairSmulLeft,cwPairSmulRight,←hs]
    field_simp [hr.ne']
  have hmem : J∈cwMatrixSpan Γ := (cwMatrixSpan Γ).smul_mem _ hA
  have hsk := cwSkewSmul r⁻¹ A ha
  have hsquare := cwSpanSkewSquare Γ hΓ hCW J hmem hsk
  rw [hJJ,neg_one_smul] at hsquare
  exact ⟨hr,hmem,hsk,hsquare,hJJ⟩

theorem actualRoundCWAlgebra : RoundCWAlgebraGoal := by
  intro n hn Γ hΓ hCW
  let S := cwMatrixSpan Γ
  have h1 : (1:CWMatrix n)∈S := Submodule.subset_span hΓ.1
  by_cases hzero : ∀ V∈S,Skew V→V=0
  · left
    intro U hU
    have hUS : U∈S := Submodule.subset_span hU
    let a := cwMatrixPair 1 U
    let V := U-a • (1:CWMatrix n)
    have hv := cwSpanSkewPart Γ hΓ hCW U hUS
    have hV0 : V=0 := hzero V hv.1 hv.2
    have hUrep : U=a • (1:CWMatrix n) := sub_eq_zero.mp hV0
    have hUU : cwMatrixPair U U=1 := by
      unfold cwMatrixPair
      exact (actualOrthogonalMatrixDot U (hΓ.2.1 U hU) (cwBase n) (cwBase n)).trans (cwBaseUnit n)
    rw [hUrep,cwPairSmulLeft,cwPairSmulRight,cwPairOne] at hUU
    have hsq : a^2=1 := by nlinarith
    have hsign : a=1 ∨ a= -1 := by
      have h : (a-1)*(a+1)=0 := by nlinarith
      exact (mul_eq_zero.mp h).imp (fun h=>by linarith) (fun h=>by linarith)
    rcases hsign with h|h
    · left;rw [hUrep,h,one_smul]
    · right;rw [hUrep,h,neg_one_smul]
  · push_neg at hzero
    obtain ⟨W,hWS,hWsk,hWne⟩ := hzero
    let r := Real.sqrt (cwMatrixPair W W)
    let J := r⁻¹ • W
    have hJ := cwSpanNormalizeSkew Γ hΓ hCW W hWS hWsk hWne
    have hJS : J∈S := hJ.2.1
    have hJsk : Skew J := hJ.2.2.1
    have hJ2 : J*J= -1 := hJ.2.2.2.1
    have hJJ : cwMatrixPair J J=1 := hJ.2.2.2.2
    by_cases hcomplex : ∀ V∈S,Skew V→cwMatrixPair V J=0→V=0
    · right;left
      refine ⟨J,hJsk,hJ2,?_⟩
      intro U hU
      have hUS : U∈S := Submodule.subset_span hU
      let a := cwMatrixPair 1 U
      let V := U-a • (1:CWMatrix n)
      have hv := cwSpanSkewPart Γ hΓ hCW U hUS
      let b := cwMatrixPair V J
      let Z := V-b • J
      have hZS : Z∈S := S.sub_mem hv.1 (S.smul_mem _ hJS)
      have hZsk : Skew Z := cwSkewSub _ _ hv.2 (cwSkewSmul b J hJsk)
      have hZJ : cwMatrixPair Z J=0 := by
        unfold Z b;rw [cwPairSubLeft,cwPairSmulLeft,hJJ,mul_one,sub_self]
      have hZ0 := hcomplex Z hZS hZsk hZJ
      have hVrep : V=b • J := sub_eq_zero.mp hZ0
      have hUrep : U=a • (1:CWMatrix n)+b • J := by
        change U-a • (1:CWMatrix n)=b • J at hVrep
        rw [←hVrep];abel
      have hUU : cwMatrixPair U U=1 := by
        unfold cwMatrixPair;exact (actualOrthogonalMatrixDot U (hΓ.2.1 U hU) (cwBase n) (cwBase n)).trans (cwBaseUnit n)
      rw [hUrep,cwPairAddLeft,cwPairSmulLeft,cwPairSmulLeft,
        cwPairAddRight,cwPairAddRight,cwPairSmulRight a,cwPairSmulRight b,
        cwPairSmulRight a,cwPairSmulRight b,cwPairOne,hJJ,cwPairOneSkew J hJsk,
        cwPairSymm J 1,cwPairOneSkew J hJsk] at hUU
      exact ⟨a,b,by nlinarith,hUrep⟩
    · push_neg at hcomplex
      obtain ⟨W',hW'S,hW'sk,hW'J,hW'ne⟩ := hcomplex
      let s := Real.sqrt (cwMatrixPair W' W')
      let K := s⁻¹ • W'
      have hK := cwSpanNormalizeSkew Γ hΓ hCW W' hW'S hW'sk hW'ne
      have hKS : K∈S := hK.2.1
      have hKsk : Skew K := hK.2.2.1
      have hK2 : K*K= -1 := hK.2.2.2.1
      have hKK : cwMatrixPair K K=1 := hK.2.2.2.2
      have hKJ : cwMatrixPair K J=0 := by unfold K;rw [cwPairSmulLeft,hW'J,mul_zero]
      have hJK : cwMatrixPair J K=0 := by rw [cwPairSymm,hKJ]
      have hanti := cwSpanSkewAnti Γ hΓ hCW J K hJS hKS hJsk hKsk
      rw [hJK,mul_zero,zero_smul] at hanti
      have hJKanti : J*K= -(K*J) := eq_neg_of_add_eq_zero_left hanti
      have hKJanti : K*J= -(J*K) := by
        have h := congrArg Neg.neg hJKanti
        simpa using h.symm
      let L := J*K
      have hLS : L∈S := cwSpanMul Γ hΓ J K hJS hKS
      have hLsk : Skew L := by
        unfold Skew L
        rw [Matrix.transpose_mul,show J.transpose= -J from hJsk,show K.transpose= -K from hKsk,
          neg_mul_neg,hJKanti,neg_neg]
      have hL2 : L*L= -1 := by
        calc
          L*L=J*(K*J)*K := by dsimp [L];noncomm_ring
          _=J*(-(J*K))*K := by rw [hKJanti]
          _= -(J*J)*(K*K) := by noncomm_ring
          _= -1 := by rw [hJ2,hK2,neg_neg,one_mul]
      have hLL : cwMatrixPair L L=1 := by
        have h := cwSpanSkewSquare Γ hΓ hCW L hLS hLsk
        rw [hL2] at h
        have hh : (-1:ℝ) • (1:CWMatrix n)=(-cwMatrixPair L L) • (1:CWMatrix n) := by
          rw [neg_one_smul];exact h
        linarith [cwPairScalarIdentityInjective hh]
      have hLJanti : L*J+J*L=0 := by
        change (J*K)*J+J*(J*K)=0
        rw [mul_assoc J K J,hKJanti,mul_neg]
        abel
      have hLKanti : L*K+K*L=0 := by
        change (J*K)*K+K*(J*K)=0
        rw [←mul_assoc K J K,hKJanti,neg_mul]
        abel
      have hLJ : cwMatrixPair L J=0 := by
        have h := cwSpanSkewAnti Γ hΓ hCW L J hLS hJS hLsk hJsk
        rw [hLJanti] at h
        have he : (0:ℝ) • (1:CWMatrix n)=(-2*cwMatrixPair L J) • (1:CWMatrix n) := by rw [zero_smul];exact h
        linarith [cwPairScalarIdentityInjective he]
      have hLK : cwMatrixPair L K=0 := by
        have h := cwSpanSkewAnti Γ hΓ hCW L K hLS hKS hLsk hKsk
        rw [hLKanti] at h
        have he : (0:ℝ) • (1:CWMatrix n)=(-2*cwMatrixPair L K) • (1:CWMatrix n) := by rw [zero_smul];exact h
        linarith [cwPairScalarIdentityInjective he]
      have hthird (Z : CWMatrix n) (hZS : Z∈S) (hZsk : Skew Z)
          (hZJ : cwMatrixPair Z J=0) (hZK : cwMatrixPair Z K=0) (hZL : cwMatrixPair Z L=0) : Z=0 := by
        have hZJa := cwSpanSkewAnti Γ hΓ hCW Z J hZS hJS hZsk hJsk
        have hZKa := cwSpanSkewAnti Γ hΓ hCW Z K hZS hKS hZsk hKsk
        have hZLa := cwSpanSkewAnti Γ hΓ hCW Z L hZS hLS hZsk hLsk
        rw [hZJ,mul_zero,zero_smul] at hZJa
        rw [hZK,mul_zero,zero_smul] at hZKa
        rw [hZL,mul_zero,zero_smul] at hZLa
        have hZJ' : Z*J= -(J*Z) := eq_neg_of_add_eq_zero_left hZJa
        have hZK' : Z*K= -(K*Z) := eq_neg_of_add_eq_zero_left hZKa
        have hcomm : Z*L=L*Z := by
          change Z*(J*K)=(J*K)*Z
          rw [←mul_assoc,hZJ',neg_mul,mul_assoc,hZK',mul_neg,neg_neg,mul_assoc]
        rw [hcomm,←two_smul ℝ (L*Z)] at hZLa
        have hLZ : L*Z=0 := (smul_eq_zero.mp hZLa).resolve_left (by norm_num)
        have he : L*(L*Z)=0 := by rw [hLZ,mul_zero]
        rw [←mul_assoc,hL2,neg_mul,one_mul] at he
        exact neg_eq_zero.mp he
      right;right
      refine ⟨J,K,hJsk,hKsk,hJ2,hK2,hJKanti,?_⟩
      intro U hU
      have hUS : U∈S := Submodule.subset_span hU
      let a := cwMatrixPair 1 U
      let V := U-a • (1:CWMatrix n)
      have hv := cwSpanSkewPart Γ hΓ hCW U hUS
      let b := cwMatrixPair V J
      let c := cwMatrixPair V K
      let d := cwMatrixPair V L
      let Z := V-b • J-c • K-d • L
      have hZS : Z∈S := S.sub_mem (S.sub_mem (S.sub_mem hv.1 (S.smul_mem _ hJS))
        (S.smul_mem _ hKS)) (S.smul_mem _ hLS)
      have hZsk : Skew Z := cwSkewSub _ _ (cwSkewSub _ _ (cwSkewSub _ _ hv.2
        (cwSkewSmul b J hJsk)) (cwSkewSmul c K hKsk)) (cwSkewSmul d L hLsk)
      have hZJ : cwMatrixPair Z J=0 := by
        unfold Z b
        simp only [cwPairSubLeft,cwPairSmulLeft,hJJ,hKJ,hLJ,mul_one,mul_zero,sub_self]
      have hZK : cwMatrixPair Z K=0 := by
        unfold Z c
        simp only [cwPairSubLeft,cwPairSmulLeft,hJK,hKK,hLK,mul_one,mul_zero,sub_self,sub_zero]
      have hZL : cwMatrixPair Z L=0 := by
        unfold Z d
        rw [cwPairSubLeft,cwPairSubLeft,cwPairSubLeft,cwPairSmulLeft b,cwPairSmulLeft c,cwPairSmulLeft (cwMatrixPair V L),
          cwPairSymm J L,cwPairSymm K L,hLJ,hLK,hLL]
        ring
      have hZ0 := hthird Z hZS hZsk hZJ hZK hZL
      have hUrep : U=a • (1:CWMatrix n)+b • J+c • K+d • L := by
        change U-a • (1:CWMatrix n)-b • J-c • K-d • L=0 at hZ0
        have h := congrArg (fun M : CWMatrix n=>M+(a • (1:CWMatrix n)+b • J+c • K+d • L)) hZ0
        abel_nf at h
        simpa only [add_assoc] using h
      have hUU : cwMatrixPair U U=1 := by
        unfold cwMatrixPair;exact (actualOrthogonalMatrixDot U (hΓ.2.1 U hU) (cwBase n) (cwBase n)).trans (cwBaseUnit n)
      have h1J := cwPairOneSkew J hJsk
      have h1K := cwPairOneSkew K hKsk
      have h1L := cwPairOneSkew L hLsk
      have hJ1 := (cwPairSymm J 1).trans h1J
      have hK1 := (cwPairSymm K 1).trans h1K
      have hL1 := (cwPairSymm L 1).trans h1L
      have hJL := (cwPairSymm J L).trans hLJ
      have hKL := (cwPairSymm K L).trans hLK
      rw [hUrep] at hUU
      simp only [cwPairAddLeft,cwPairAddRight,cwPairSmulLeft,cwPairSmulRight,
        cwPairOne,hJJ,hKK,hLL,h1J,h1K,h1L,hJ1,hK1,hL1,hJK,hKJ,hJL,hKL,hLJ,hLK] at hUU
      exact ⟨a,b,c,d,by nlinarith,hUrep⟩

end
end HomogeneousRanders
