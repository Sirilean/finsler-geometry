import HomogeneousRanders.ActualMixedFlagJacobiJet

/-! The actual inverse-Hessian correction D is symmetric. Its
genuine residual A D=−Q/c, A=cI+QM, and symmetry of the actual
Hessian Q and M show A D Aᵀ symmetric; invertibility of A then
gives D=Dᵀ. Hence equal quadratic readings on unit vectors
determine the full matrix, not only its symmetric part. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff

theorem actualPhiHessSymmetric {k : ℕ} (hk : 2≤k) (F : SphereMetric (QIndex k))
    (v : Vec (Fin 3)) (hv : dot v v<1) :
    (phiHess hk F v).transpose=phiHess hk F v := by
  have hs0 : ContDiffAt ℝ 2 (phiFromSupport hk F) v := (mixedProfileSmoothAt hk F v hv).of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))
  have hs := hs0.isSymmSndFDerivAt (by simp)
  ext i j
  rw [Matrix.transpose_apply,phiHessEntry hk F v hv j i,phiHessEntry hk F v hv i j]
  exact hs _ _

theorem actualMixedDSymmetric {k : ℕ} (hk : 2≤k) (F : SphereMetric (QIndex k))
    (hF : SpInvariant F) (v : Vec (Fin 3)) (hv : dot v v<1) :
    (mixedD hk F v).transpose=mixedD hk F v := by
  let c := phiC hk F v
  let Q := phiHess hk F v
  let M := mixedM v
  let A := c • (1:Matrix (Fin 3) (Fin 3) ℝ)+Q*M
  let D := mixedD hk F v
  have hQ : Q.transpose=Q := actualPhiHessSymmetric hk F v hv
  have hM : M.transpose=M := by ext i j;simp [M,mixedM,Matrix.one_apply,eq_comm,mul_comm]
  have hdet : A.det≠0 := (actualMixedCPositiveAndDet k hk F hF v hv).2
  have hdetT : A.transpose.det≠0 := by rwa [Matrix.det_transpose]
  have hAD : A*D=(-c⁻¹) • Q := by
    change A*((-c⁻¹) • (A⁻¹*Q))=(-c⁻¹) • Q
    rw [Matrix.mul_smul,←Matrix.mul_assoc,Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet),Matrix.one_mul]
  have hQA : Q*A.transpose=A*Q := by
    unfold A
    rw [Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_one,Matrix.transpose_mul,hQ,hM,
      Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,
      Matrix.mul_assoc]
  have hh : A*D*A.transpose=(-c⁻¹) • (Q*A.transpose) := by rw [hAD,Matrix.smul_mul]
  have ht := congrArg Matrix.transpose hh
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_smul,
    Matrix.transpose_mul,Matrix.transpose_transpose,hQ,←hQA,←Matrix.mul_assoc] at ht
  have he : A*D.transpose*A.transpose=A*D*A.transpose := ht.trans hh.symm
  have he' := congrArg (fun X=>A⁻¹*X*(A.transpose)⁻¹) he
  dsimp only at he'
  simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv A.transpose (isUnit_iff_ne_zero.mpr hdetT),Matrix.mul_one] at he'
  simpa only [←Matrix.mul_assoc,Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet),Matrix.one_mul] using he'

theorem symmetricMatrixScalarFromUnitQuadratic {n : ℕ} (hn : 1≤n)
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.transpose=D)
    (h : ∀ u v : Vec (Fin n),dot u u=1→dot v v=1→
      dot (matrixAct D u) u=dot (matrixAct D v) v) :
    ∃ d : ℝ,D=d • (1:Matrix (Fin n) (Fin n) ℝ) := by
  let e := localBasis (⟨0,by omega⟩ : Fin n)
  let d := dot (matrixAct D e) e
  have hq : ∀ u : Vec (Fin n),dot (matrixAct D u) u=d*dot u u := by
    intro u
    by_cases hu : u=0
    · simp [hu,dot,matrixAct]
    · let R := roundLength u
      let v := R⁻¹ • u
      have hR : 0<R := roundLengthPositive u hu
      have hv : dot v v=1 := normalizedRoundDirection u hu
      have h' := h v e hv (by simp [e,dot,localBasis,mul_ite])
      have he : u=R • v := by unfold v;rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul]
      rw [he,matrixActSmulVector,dotSmulLeft,dotSmulRight (matrixAct D v) v R,dotSmulLeft (R • v) v R,dotSmulRight v v R,h']
      change R*(R*d)=d*(R*(R*dot v v))
      rw [hv]
      ring
  have hs : ∀ u v,dot (matrixAct D u) v=dot (matrixAct D v) u := by
    intro u v
    rw [dotTransposeAction D u v,hD,dotSwapActual]
  refine ⟨d,matrixScalarFromPairing D d ?_⟩
  intro u v
  have hh := hq (u+v)
  rw [matrixActAddActual,dotAddLeft,dotAddRight,dotAddRight,dotAddLeft,dotAddRight,dotAddRight,
    hq u,hq v,hs v u,dotSwapActual v u] at hh
  nlinarith

end
end HomogeneousRanders
