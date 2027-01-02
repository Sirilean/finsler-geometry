import HomogeneousRanders.ActualNavigationForwardDistance

/-! Nonzero-wind CW subgroups are scalar. Both U and Uᵀ have
constant forward displacements s,t. The actual distance-root
equations give two linear constraints on the commuting
symmetric real and imaginary parts of U. Their determinant
is -sin(b(s+t)); a nontrivial zero would force both
b(s+t)=pi and s+t=pi, impossible for b<1. This argument avoids
assuming or importing a unitary spectral classification. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Set
variable {n : ℕ}

theorem actualMatrixSymmetricPartConstant (M : CWMatrix n) (c : ℝ)
    (h : ∀ x,OnSphere x→dot x (ambientAct M x)=c) :
    M+M.transpose=(2*c) • (1:CWMatrix n) := by
  have hself (x : Vec (Fin (n+1))) : dot x (ambientAct M x)=c*dot x x := by
    by_cases hz : x=0
    · simp [hz,ambientAct,dot]
    · let r := roundLength x
      let y := r⁻¹ • x
      have hr : 0<r := roundLengthPositive x hz
      have hy : OnSphere y := normalizedRoundDirection x hz
      have he : r • y=x := by dsimp [y];rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
      rw [←he,show ambientAct M (r • y)=r • ambientAct M y from (navigationWindLinear M).map_smul _ _,
        dotSmulLeft _ y r,dotSmulRight y _ r,dotSmulLeft _ y r,dotSmulRight y y r,h y hy,show dot y y=1 from hy]
      ring
  have hcross (x y : Vec (Fin (n+1))) :
      dot x (ambientAct M y)+dot y (ambientAct M x)=2*c*dot x y := by
    have h' := hself (x+y)
    rw [show ambientAct M (x+y)=ambientAct M x+ambientAct M y from (navigationWindLinear M).map_add _ _,dotAddLeft,dotAddRight,dotAddRight,hself x,hself y,
      dotAddLeft,dotAddRight,dotAddRight,dotComm y x] at h'
    linarith
  apply cwMatrixActExt
  intro y
  apply pairingSeparates
  intro x
  rw [cwMatrixActAdd,dotAddRight,←navigationWindDotTranspose M x y,dotComm (ambientAct M x) y,
    hcross]
  change _ = dot x (matrixAct ((2*c) • (1:CWMatrix n)) y)
  rw [matrixActSmulActual,matrixActOne,dotSmulRight]

theorem actualMatrixIsometryCommutesWind
    (F : SphereMetric (Fin (n+1))) (A U : CWMatrix n) (hA : Skew A)
    (hNav : NavigationSupport F.F A) (hU : Orthogonal U)
    (hIso : ∀ x y,OnSphere x→Tangent x y→F.F (ambientAct U x) (ambientAct U y)=F.F x y) :
    U*A=A*U := by
  let D := navigationLinearDiffeomorphism (navigationWindLinear U) (actualOrthogonalMatrixDot U hU)
  have hrep : ∀ x,OnSphere x→D.f x=ambientAct U x := fun x _=>rfl
  have hD : MetricIsometry F D := by
    intro x y hx hy
    rw [hrep x hx,actualSphereMatrixDerivative D U hrep x y hx hy]
    exact hIso x y hx hy
  apply cwMatrixActExt
  intro y
  have h (x : Vec (Fin (n+1))) (hx : OnSphere x) :
      ambientAct U (ambientAct A x)=ambientAct A (ambientAct U x) := by
    have he := actualNavigationIsometryPreservesWind F D hD x (ambientAct A x)
      (ambientAct A (D.f x)) hx (actualNavigationWindTangent A hA x)
      (actualNavigationWindTangent A hA (D.f x))
      (fun p hp=>hNav x p hx hp) (fun p hp=>hNav (D.f x) p (D.intoSphere x hx) hp)
    rw [actualSphereMatrixDerivative D U hrep x _ hx (actualNavigationWindTangent A hA x),hrep x hx] at he
    exact he
  by_cases hy : y=0
  · subst y;exact (navigationWindLinear (U*A)).map_zero.trans (navigationWindLinear (A*U)).map_zero.symm
  · let r := roundLength y
    let x := r⁻¹ • y
    have hr : 0<r := roundLengthPositive y hy
    have hx : OnSphere x := normalizedRoundDirection y hy
    have he : r • x=y := by dsimp [x];rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    rw [←he,show ambientAct (U*A) (r • x)=r • ambientAct (U*A) x from (navigationWindLinear (U*A)).map_smul _ _,
      show ambientAct (A*U) (r • x)=r • ambientAct (A*U) x from (navigationWindLinear (A*U)).map_smul _ _]
    change r • matrixAct (U*A) x=r • matrixAct (A*U) x
    rw [matrixActMulActual,matrixActMulActual]
    exact congrArg (fun z => r • z) (h x hx)

theorem actualWindComplexMatrix (A : CWMatrix n) (b : ℝ)
    (hA : Skew A) (hb : ConstantLength A b) (hb0 : 0<b) :
    let J := b⁻¹ • A
    Skew J ∧ J*J= -1 := by
  let J := b⁻¹ • A
  have hsk := cwSkewSmul b⁻¹ A hA
  have hAA : A*A=-(b^2) • (1:CWMatrix n) := by
    have h := hb
    change A.transpose*A=b^2 • (1:CWMatrix n) at h
    rw [show A.transpose= -A from hA,neg_mul] at h
    have hh := congrArg Neg.neg h
    simpa [neg_smul] using hh
  have hJ2 : J*J= -1 := by
    unfold J
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,hAA,smul_smul]
    have he : (b⁻¹*b⁻¹)*-(b^2)= -1 := by field_simp [hb0.ne']
    rw [he,neg_one_smul]
  exact ⟨hsk,hJ2⟩

theorem actualNavigationRotationMatrix
    (A : CWMatrix n) (b t : ℝ) (hb : b≠0) (x : Vec (Fin (n+1))) :
    actualNavigationRotation A b t x=
      ambientAct (Real.cos (b*t) • (1:CWMatrix n)+Real.sin (b*t) • (b⁻¹ • A)) x := by
  rw [actualNavigationRotation,if_neg hb,complexScalarRotationApply,
    cwMatrixActAdd]
  change _ = matrixAct (Real.cos (b*t) • (1:CWMatrix n)) x + matrixAct (Real.sin (b*t) • (b⁻¹ • A)) x
  rw [matrixActSmulActual,matrixActSmulActual,matrixActOne,matrixActSmulActual]
  rfl

theorem actualNonzeroWindCW : NonzeroWindCWGoal := by
  intro n hn F A b hA hb hb0 hb1 hNav Γ hΓ hIso hCW U hU
  let J := b⁻¹ • A
  have hJ := actualWindComplexMatrix A b hA hb hb0
  have hJsk : Skew J := hJ.1
  have hJ2 : J*J= -1 := hJ.2
  have hUO := hΓ.2.1 U hU
  have hUt := hΓ.2.2.1 U hU
  have hcomm := actualMatrixIsometryCommutesWind F A U hA hNav hUO (hIso U hU)
  have hUJ : U*J=J*U := by
    unfold J;rw [mul_smul_comm,smul_mul_assoc,hcomm]
  have hUtJ : U.transpose*J=J*U.transpose := by
    have h := congrArg Matrix.transpose hUJ
    rw [Matrix.transpose_mul,Matrix.transpose_mul,show J.transpose= -J from hJsk,neg_mul,mul_neg] at h
    exact neg_injective h.symm
  obtain ⟨s,hs⟩ := hCW U hU
  obtain ⟨t,ht⟩ := hCW U.transpose hUt
  let S := (1/2:ℝ) • (U+U.transpose)
  let T := (-1/2:ℝ) • (J*(U-U.transpose))
  have hrot (V : CWMatrix n) (hV : Orthogonal V) (r : ℝ)
      (hr : ∀ x,OnSphere x→forwardDistance F x (ambientAct V x)=r) :
      r∈Icc 0 Real.pi ∧
      (∀ x,OnSphere x→dot x (ambientAct ((Real.cos (b*r) • (1:CWMatrix n)-
        Real.sin (b*r) • J)*V) x)=Real.cos r) := by
    have root (x : Vec (Fin (n+1))) (hx : OnSphere x) :
        r∈Icc 0 Real.pi ∧ actualNavigationAngle A b x (ambientAct V x) r=r := by
      have hVx : OnSphere (ambientAct V x) := (actualOrthogonalMatrixDot V hV x x).trans hx
      obtain ⟨z,hz,_⟩ := actualNavigationForwardDistance (by omega : 1≤n) F A b hA hb hb0.le hb1 hNav
        x (ambientAct V x) hx hVx
      have he : z=r := hz.2.2.symm.trans (hr x hx)
      rw [he] at hz; exact ⟨hz.1,hz.2.1⟩
    refine ⟨(root (cwBase n) (cwBaseUnit n)).1,?_⟩
    intro x hx
    have h := (root x hx).2
    unfold actualNavigationAngle at h
    rw [actualNavigationRotationMatrix A b (-r) hb0.ne',mul_neg,Real.cos_neg,Real.sin_neg] at h
    have he : Real.cos (b*r) • (1:CWMatrix n)+(-Real.sin (b*r)) • J=
        Real.cos (b*r) • (1:CWMatrix n)-Real.sin (b*r) • J := by rw [neg_smul,sub_eq_add_neg]
    let W := Real.cos (b*r) • (1:CWMatrix n)-Real.sin (b*r) • J
    have hm : ambientAct (W*V) x = ambientAct W (ambientAct V x) := matrixActMulActual _ _ _
    rw [he,←hm] at h
    have hc := congrArg Real.cos h
    have hd := actualRoundUnitDotBounds x (ambientAct
      ((Real.cos (b*r) • (1:CWMatrix n)-Real.sin (b*r) • J)*V) x) hx
      (by
        rw [hm]
        have hrw := actualNavigationRotationMatrix A b (-r) hb0.ne' (ambientAct V x)
        rw [mul_neg,Real.cos_neg,Real.sin_neg,he] at hrw
        rw [←hrw]
        exact (actualNavigationRotationDot A b hA hb (-r) _ _).trans
          ((actualOrthogonalMatrixDot V hV x x).trans hx))
    rwa [Real.cos_arccos hd.1 hd.2] at hc
  obtain ⟨hsI,hsdot⟩ := hrot U hUO s hs
  have hUtO : Orthogonal U.transpose := by
    unfold Orthogonal
    rw [Matrix.transpose_transpose]
    exact ⟨hUO.2,hUO.1⟩
  obtain ⟨htI,htdot⟩ := hrot U.transpose hUtO t ht
  have hM1 := actualMatrixSymmetricPartConstant _
    (Real.cos s) hsdot
  have hM2 := actualMatrixSymmetricPartConstant _
    (Real.cos t) htdot
  have eq1 : Real.cos (b*s) • S+Real.sin (b*s) • T=Real.cos s • (1:CWMatrix n) := by
    have he : (Real.cos (b*s) • (1:CWMatrix n)-Real.sin (b*s) • J)*U+
        ((Real.cos (b*s) • (1:CWMatrix n)-Real.sin (b*s) • J)*U).transpose=
        (2:ℝ) • (Real.cos (b*s) • S+Real.sin (b*s) • T) := by
      rw [Matrix.transpose_mul,Matrix.transpose_sub,Matrix.transpose_smul,Matrix.transpose_smul,
        Matrix.transpose_one,show J.transpose= -J from hJsk,smul_neg]
      rw [sub_neg_eq_add,sub_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,
        one_mul,mul_one,hUtJ]
      unfold S T
      simp only [mul_sub,smul_add,smul_sub,smul_smul]
      module
    rw [he] at hM1
    ext i j
    have hh := congrFun (congrFun hM1 i) j
    simp only [Matrix.smul_apply,smul_eq_mul] at hh ⊢
    linarith
  have eq2 : Real.cos (b*t) • S-Real.sin (b*t) • T=Real.cos t • (1:CWMatrix n) := by
    have he : (Real.cos (b*t) • (1:CWMatrix n)-Real.sin (b*t) • J)*U.transpose+
        ((Real.cos (b*t) • (1:CWMatrix n)-Real.sin (b*t) • J)*U.transpose).transpose=
        (2:ℝ) • (Real.cos (b*t) • S-Real.sin (b*t) • T) := by
      rw [Matrix.transpose_mul,Matrix.transpose_sub,Matrix.transpose_smul,Matrix.transpose_smul,
        Matrix.transpose_one,show J.transpose= -J from hJsk,smul_neg,Matrix.transpose_transpose]
      rw [sub_neg_eq_add,sub_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,
        one_mul,mul_one,hUJ]
      unfold S T
      simp only [mul_sub,smul_add,smul_sub,smul_smul]
      module
    rw [he] at hM2
    ext i j
    have hh := congrFun (congrFun hM2 i) j
    simp only [Matrix.smul_apply,smul_eq_mul] at hh ⊢
    linarith
  by_cases hsum : s+t=0
  · have hs0 : s=0 := by linarith [hsI.1,htI.1]
    have hfix (x : Vec (Fin (n+1))) (hx : OnSphere x) : ambientAct U x=x := by
      have h := hsdot x hx
      rw [hs0,mul_zero,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,sub_zero,one_mul] at h
      have hUxx := actualOrthogonalMatrixDot U hUO x x
      have hzero : dot (ambientAct U x-x) (ambientAct U x-x)=0 := by
        rw [dotSubLeft,dotSubRight,dotSubRight,hUxx,show dot x x=1 from hx,dotComm (ambientAct U x) x,h]
        ring
      exact sub_eq_zero.mp (roundDotSelfZero _ hzero)
    have hU1 : U=1 := by
      ext i j
      have h := congrFun (hfix (localBasis j) (actualCoordinateBasisSphere j)) i
      simpa [ambientAct,localBasis,mul_ite,Matrix.one_apply,eq_comm] using h
    exact ⟨1,0,by norm_num,by rw [hU1];simp⟩
  have hsumpos : 0<s+t := lt_of_le_of_ne (add_nonneg hsI.1 htI.1) (Ne.symm hsum)
  have hdet : Real.sin (b*(s+t))≠0 := by
    intro hsin
    obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp hsin
    have hk0 : 0<k := by
      have h : 0<(k:ℝ) := by
        by_contra! hh
        have h' := mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hh
        rw [mul_comm] at h'
        nlinarith [mul_pos hb0 hsumpos]
      exact_mod_cast h
    have hk2 : k<2 := by
      have h : (k:ℝ)<2 := by
        by_contra! hh
        have hh' := mul_le_mul_of_nonneg_right hh Real.pi_pos.le
        nlinarith [mul_pos (sub_pos.mpr hb1) hsumpos,hsI.2,htI.2]
      exact_mod_cast h
    have hk1 : k=1 := by omega
    rw [hk1,Int.cast_one,one_mul] at hk
    have hbt : b*t=Real.pi-b*s := by nlinarith
    rw [hbt,Real.cos_pi_sub,Real.sin_pi_sub,neg_smul] at eq2
    have hcos : Real.cos t= -Real.cos s := by
      have he : Real.cos t • (1:CWMatrix n)=(-Real.cos s) • (1:CWMatrix n) := by
        rw [←eq2,neg_smul,←eq1];abel
      exact cwPairScalarIdentityInjective he
    have hst : t=Real.pi-s := Real.strictAntiOn_cos.injOn htI
      ⟨by linarith [hsI.2],by linarith [hsI.1]⟩ (by rw [Real.cos_pi_sub,hcos])
    have hsum' : s+t=Real.pi := by linarith
    rw [hsum'] at hk
    nlinarith [mul_pos (sub_pos.mpr hb1) Real.pi_pos]
  let det := Real.sin (b*(s+t))
  let a := (Real.sin (b*t)*Real.cos s+Real.sin (b*s)*Real.cos t)/det
  let v := (Real.cos (b*t)*Real.cos s-Real.cos (b*s)*Real.cos t)/det
  have hS : S=a • (1:CWMatrix n) := by
    ext i j
    have h1 := congrFun (congrFun eq1 i) j
    have h2 := congrFun (congrFun eq2 i) j
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at h1 h2 ⊢
    dsimp [a,det]
    field_simp [hdet]
    rw [mul_add,Real.sin_add]
    nlinarith [congrArg (fun z=>Real.sin (b*t)*z) h1,congrArg (fun z=>Real.sin (b*s)*z) h2]
  have hT : T=v • (1:CWMatrix n) := by
    ext i j
    have h1 := congrFun (congrFun eq1 i) j
    have h2 := congrFun (congrFun eq2 i) j
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at h1 h2 ⊢
    dsimp [v,det]
    field_simp [hdet]
    rw [mul_add,Real.sin_add]
    nlinarith [congrArg (fun z=>Real.cos (b*t)*z) h1,congrArg (fun z=>Real.cos (b*s)*z) h2]
  have hUrep : U=a • (1:CWMatrix n)+v • J := by
    have he : S+J*T=U := by
      unfold S T
      rw [mul_smul_comm,←mul_assoc,hJ2,neg_mul,one_mul,smul_neg,←neg_smul,show -(-1/2:ℝ)=1/2 by norm_num,
        smul_add,smul_sub]
      module
    rw [hS,hT,mul_smul_comm,mul_one] at he
    exact he.symm
  have hnorm : a^2+v^2=1 := by
    have h := hUO.1
    rw [hUrep,Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_smul,Matrix.transpose_one,
      show J.transpose= -J from hJsk,smul_neg] at h
    have he : (a • (1:CWMatrix n)+ -(v • J))*(a • (1:CWMatrix n)+v • J)=
        (a^2+v^2) • (1:CWMatrix n) := by
      simp only [add_mul,mul_add,neg_mul,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,hJ2]
      module
    rw [he] at h
    replace h := h.trans (one_smul ℝ (1:CWMatrix n)).symm
    exact cwPairScalarIdentityInjective h
  refine ⟨a,v,hnorm,?_⟩
  rw [hUrep]
  unfold J
  rw [smul_smul,div_eq_mul_inv]

end
end HomogeneousRanders
