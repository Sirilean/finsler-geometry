import HomogeneousRanders.MixedAdjoint

/-!
# Invertibility of the actual small mixed matrix

A vector in the kernel of cI+QM would give a vector L*a on which the
actual positive normal Hessian vanishes. Hence L*a=0, and the
kernel equation gives a=0 since c>0. This proves the original
MixedCPositiveGoal, including the determinant condition, without
assuming Q invertible.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open scoped ContDiff

theorem phiHessEntry {k : ℕ} (hk : 2≤k) (F : SphereMetric (QIndex k))
    (v : Vec (Fin 3)) (hv : dot v v<1) (i j : Fin 3) :
    phiHess hk F v i j=
      ((fderiv ℝ (fderiv ℝ (phiFromSupport hk F)) v) (localBasis j)) (localBasis i) := by
  let Φ := phiFromSupport hk F
  have hs := (mixedProfileSmoothAt hk F v hv).fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)
  have h := hs.hasFDerivAt.clm_apply (hasFDerivAt_const (localBasis i) v)
  change fderiv ℝ (fun w => fderiv ℝ Φ w (localBasis i)) v (localBasis j)=_
  rw [h.fderiv]
  simp

theorem phiHessMatrixAction {k : ℕ} (hk : 2≤k) (F : SphereMetric (QIndex k))
    (v u w : Vec (Fin 3)) (hv : dot v v<1) :
    dot (matrixAct (phiHess hk F v) u) w =
      ((fderiv ℝ (fderiv ℝ (phiFromSupport hk F)) v) u) w := by
  rw [hessianBilinearExpansion]
  unfold dot matrixAct
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  rw [phiHessEntry hk F v hv]

theorem matrixActAddMatrices {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (u : Vec (Fin n)) :
    matrixAct (A+B) u=matrixAct A u+matrixAct B u := by
  funext i
  simp [matrixAct,add_mul,Finset.sum_add_distrib]

theorem matrixActOne {n : ℕ} (u : Vec (Fin n)) :
    matrixAct (1 : Matrix (Fin n) (Fin n) ℝ) u=u := by
  classical
  funext i
  simp [matrixAct,Matrix.one_apply]

theorem matrixActSubVector {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u w : Vec (Fin n)) :
    matrixAct A (u-w)=matrixAct A u-matrixAct A w := by
  funext i
  simp [matrixAct,mul_sub,Finset.sum_sub_distrib]

theorem matrixActZeroVector {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixAct A 0=0 := by funext i; simp [matrixAct]

theorem actualMixedSmallMatrixKernel {k : ℕ}
    (hk : 2≤k) (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (v a : Vec (Fin 3)) (hv : dot v v<1)
    (hker : matrixAct ((phiC hk F v • (1 : Matrix (Fin 3) (Fin 3) ℝ))+
        phiHess hk F v*mixedM v) a=0) :
    a=0 := by
  let x := baseX (by omega : 1≤k)
  let p := mixedRepresentative hk (imag3 v)
  let c := phiC hk F v
  let Q := phiHess hk F v
  let M := mixedM v
  let W := mixedAdjoint x p a
  have hx : OnSphere x := quaternionicBaseXUnit _
  have hpp : dot p p=1 := mixedRepresentativeUnit hk _ (by rw [imag3Norm]; exact hv.le)
  have hp : Tangent x p := by
    change dot x p=0
    rw [←qHermRealPart]
    change (qHerm (fromReal (baseX _)) (fromReal (mixedRepresentative hk (imag3 v)))).r=0
    rw [mixedRepresentativeMoment]
    rfl
  have hWp : dot p W=0 := mixedAdjointNormal x p a hpp
  have hW : Tangent x W := mixedAdjointTangent x p a hp hpp
  have hvp : momentCoordinates x p=v := by
    unfold momentCoordinates
    change imagCoordinates (qHerm (fromReal (baseX _)) (fromReal (mixedRepresentative hk (imag3 v))))=v
    rw [mixedRepresentativeMoment]
    funext i
    fin_cases i <;> simp [imagCoordinates,imag3]
  have hLW : momentCoordinates x W=matrixAct M a := by
    unfold W
    rw [actualMixedGramLLt x p a hx hpp,hvp]
  have hc : 0<c := actualMixedCPositive hk F hF v hv
  have hpair : dot W W=dot (matrixAct M a) a := by
    change dot W (mixedAdjoint x p a)=_
    rw [mixedAdjointPairing x p W a hpp hWp,hLW]
  have hker' : c • a+matrixAct Q (matrixAct M a)=0 := by
    change matrixAct (c • (1 : Matrix (Fin 3) (Fin 3) ℝ)+Q*M) a=0 at hker
    rw [matrixActAddMatrices,matrixActSmulActual,matrixActOne,matrixActMulActual] at hker
    exact hker
  have hBzero : supportHessian F x p W W=0 := by
    rw [actualMixedNormalHessian hk F hF x p W W hx hp hpp hW hW hWp hWp (by rwa [hvp]),
      hvp,hLW,hpair,←phiHessMatrixAction hk F v _ _ hv]
    change c*dot (matrixAct M a) a+
      dot (matrixAct Q (matrixAct M a)) (matrixAct M a)=0
    have h := congrArg (fun z => dot z (matrixAct M a)) hker'
    dsimp only at h
    rw [dotAddLeft,dotSmulLeft,dotSwapActual a (matrixAct M a)] at h
    simpa [dot] using h
  have hW0 : W=0 := by
    by_contra! hne
    have hpos := actualSupportHessianNormalPositive F x p W hx hp hpp hW hWp hne
    linarith
  have hMa : matrixAct M a=0 := by
    rw [hW0] at hLW
    have hz : momentCoordinates x (0 : Vec (QIndex k))=0 := by
      have h := momentCoordinatesScaleRight x (0 : Vec (QIndex k)) 0
      simpa using h
    exact hLW.symm.trans hz
  rw [hMa,matrixActZeroVector,add_zero] at hker'
  exact (smul_eq_zero.mp hker').resolve_left (ne_of_gt hc)

theorem actualMixedCPositiveAndDet : MixedCPositiveGoal := by
  intro k hk F hF v hv
  refine ⟨actualMixedCPositive hk F hF v hv,?_⟩
  let A := phiC hk F v • (1 : Matrix (Fin 3) (Fin 3) ℝ)+phiHess hk F v*mixedM v
  have hInj : Function.Injective A.mulVec := by
    intro u w he
    have hEq : matrixAct A u=matrixAct A w := he
    have hz : matrixAct A (u-w)=0 := by rw [matrixActSubVector,hEq,sub_self]
    exact sub_eq_zero.mp (actualMixedSmallMatrixKernel hk F hF v (u-w) hv hz)
  have hunit : IsUnit A := Matrix.mulVec_injective_iff_isUnit.mp hInj
  exact ((Matrix.isUnit_iff_isUnit_det A).mp hunit).ne_zero

end
end HomogeneousRanders
