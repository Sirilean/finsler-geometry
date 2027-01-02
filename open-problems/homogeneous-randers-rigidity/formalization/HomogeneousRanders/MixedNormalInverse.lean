import HomogeneousRanders.MixedMatrixInvertibility

/-!
# Actual Woodbury formula on the original normal fibre

The small matrix correction D is exactly the expression in the
manuscript. Its residual follows by multiplying the genuine inverse
of cI+QM. The normal B inverse follows from the actual L and L*
pairings, not from an assumed diagonalization.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators

theorem mixedDResidualActual {k : ℕ} (hk : 2≤k) (F : SphereMetric (QIndex k))
    (hF : SpInvariant F) (v : Vec (Fin 3)) (hv : dot v v<1) :
    let c := phiC hk F v
    let Q := phiHess hk F v
    c • mixedD hk F v+c⁻¹ • Q+Q*mixedM v*mixedD hk F v=0 := by
  let c := phiC hk F v
  let Q := phiHess hk F v
  let M := mixedM v
  let A := c • (1 : Matrix (Fin 3) (Fin 3) ℝ)+Q*M
  let D := mixedD hk F v
  have hdet : Matrix.det A≠0 := (actualMixedCPositiveAndDet k hk F hF v hv).2
  have hI : A*A⁻¹=1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)
  have hAD : A*D=(-c⁻¹) • Q := by
    change A*((-c⁻¹) • (A⁻¹*Q))=(-c⁻¹) • Q
    rw [Matrix.mul_smul,←Matrix.mul_assoc,hI,Matrix.one_mul]
  change c • D+c⁻¹ • Q+Q*M*D=0
  change (c • (1 : Matrix (Fin 3) (Fin 3) ℝ)+Q*M)*D=(-c⁻¹) • Q at hAD
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,neg_smul] at hAD
  rw [add_comm (c • D) (c⁻¹ • Q),add_assoc,hAD,add_neg_cancel]

theorem mixedDResidualApplyActual {k : ℕ} (hk : 2≤k) (F : SphereMetric (QIndex k))
    (hF : SpInvariant F) (v a : Vec (Fin 3)) (hv : dot v v<1) :
    let c := phiC hk F v
    let Q := phiHess hk F v
    let D := mixedD hk F v
    c • matrixAct D a+c⁻¹ • matrixAct Q a+
      matrixAct Q (matrixAct (mixedM v) (matrixAct D a))=0 := by
  have h := congrArg (fun X => matrixAct X a) (mixedDResidualActual hk F hF v hv)
  simp only [matrixActAddMatrices,matrixActSmulActual,matrixActMulActual] at h
  have hz : matrixAct (0 : Matrix (Fin 3) (Fin 3) ℝ) a=0 := by funext i; simp [matrixAct]
  simpa [hz] using h

/-- Exact inverse normal-vector pairing: no abstract coordinate
identification is inserted. Z and the output W stay in the true
normal tangent-plane of the chosen unit covector. -/
theorem actualMixedNormalInversePairing {k : ℕ}
    (hk : 2≤k) (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (x p Z Z' : Vec (QIndex k)) (hx : OnSphere x) (hp : Tangent x p)
    (hpp : dot p p=1) (hZ : Tangent x Z) (hZp : dot p Z=0)
    (hZ' : Tangent x Z') (hZ'p : dot p Z'=0)
    (y : Vec (QIndex k)) (hy : DualVelocity F x p y)
    (hv : dot (momentCoordinates x p) (momentCoordinates x p)<1) :
    let v := momentCoordinates x p
    support F.F x p*fibreHessian F.F x y Z Z' =
      (phiC hk F v)⁻¹*dot Z Z' +
      dot (matrixAct (mixedD hk F v) (momentCoordinates x Z)) (momentCoordinates x Z') := by
  let v := momentCoordinates x p
  let c := phiC hk F v
  let Q := phiHess hk F v
  let D := mixedD hk F v
  let a := momentCoordinates x Z
  let T := mixedAdjoint x p (matrixAct D a)
  let W := c⁻¹ • Z+T
  have hc : 0<c := actualMixedCPositive hk F hF v hv
  have hTt : Tangent x T := mixedAdjointTangent x p _ hp hpp
  have hTp : dot p T=0 := mixedAdjointNormal x p _ hpp
  have hWt : Tangent x W := by
    change dot x (c⁻¹ • Z+T)=0
    rw [dotAddRight,dotSmulRight,show dot x Z=0 from hZ,show dot x T=0 from hTt, mul_zero,add_zero]
  have hWp : dot p W=0 := by
    unfold W
    rw [dotAddRight,dotSmulRight,hZp,hTp,mul_zero,add_zero]
  have hLW : momentCoordinates x W=c⁻¹ • a+
      matrixAct (mixedM v) (matrixAct D a) := by
    unfold W T
    rw [momentCoordinatesAdd,momentCoordinatesScaleRight,actualMixedGramLLt x p _ hx hpp]
  have hres := mixedDResidualApplyActual hk F hF v a hv
  have hB : ∀ V, Tangent x V → dot p V=0 →
      supportHessian F x p W V=dot Z V := by
    intro V hV hVp
    rw [actualMixedNormalHessian hk F hF x p W V hx hp hpp hWt hV hWp hVp hv,
      ←phiHessMatrixAction hk F v _ _ hv,hLW,matrixActAddActual,matrixActSmulVector]
    have hWT : dot W V = c⁻¹*dot Z V+
        dot (momentCoordinates x V) (matrixAct D a) := by
      unfold W T
      rw [dotAddLeft,dotSmulLeft,dotSwapActual (mixedAdjoint x p (matrixAct D a)) V,
        mixedAdjointPairing x p V _ hpp hVp]
    rw [hWT,dotAddLeft,dotSmulLeft]
    rw [dotSwapActual (momentCoordinates x V) (matrixAct D a)]
    have h := congrArg (fun z => dot z (momentCoordinates x V)) hres
    dsimp only at h
    simp only [dotAddLeft,dotSmulLeft] at h
    have hz : dot (0 : Vec (Fin 3)) (momentCoordinates x V)=0 := by simp [dot]
    rw [hz] at h
    change c*(c⁻¹*dot Z V+dot (matrixAct D a) (momentCoordinates x V))+
      (c⁻¹*dot (matrixAct Q a) (momentCoordinates x V)+
       dot (matrixAct Q (matrixAct (mixedM v) (matrixAct D a))) (momentCoordinates x V))=dot Z V
    have hinv : c*c⁻¹=1 := mul_inv_cancel₀ (ne_of_gt hc)
    linear_combination h+dot Z V*hinv
  obtain ⟨W₀,hW₀,hunique⟩ := actualRestrictedDualInverseGeneral F x p y hx hp hpp hy Z hZ hZp
  have hWW : W=W₀ := by
    let U := W-W₀
    have hUt : Tangent x U := by
      change dot x (W-W₀)=0
      rw [dotSubRight,show dot x W=0 from hWt,show dot x W₀=0 from hW₀.1,sub_zero]
    have hUp : dot p U=0 := by
      unfold U
      rw [dotSubRight,hWp,hW₀.2.1,sub_zero]
    have hz : supportHessian F x p U U=0 := by
      change supportHessian F x p (W-W₀) U=0
      unfold supportHessian
      rw [map_sub (fderiv ℝ (fderiv ℝ (support F.F x)) p) W W₀,ContinuousLinearMap.sub_apply]
      change supportHessian F x p W U-supportHessian F x p W₀ U=0
      rw [hB U hUt hUp,hW₀.2.2.1 U hUt hUp,sub_self]
    have hu0 : U=0 := by
      by_contra! hne
      have hpos := actualSupportHessianNormalPositive F x p U hx hp hpp hUt hUp hne
      linarith
    exact sub_eq_zero.mp hu0
  have hpne : p≠0 := by intro he; rw [he] at hpp; simp [dot] at hpp
  have hH := supportPositiveAtTangent F x p hx hp hpne (supportSetsBounded F x p hx hp hpne p)
  have he := hW₀.2.2.2 Z' hZ' hZ'p
  rw [←hWW] at he
  rw [he]
  have hpair : dot W Z'=c⁻¹*dot Z Z'+
      dot (matrixAct D a) (momentCoordinates x Z') := by
    unfold W T
    rw [dotAddLeft,dotSmulLeft,dotSwapActual (mixedAdjoint x p (matrixAct D a)) Z',
      mixedAdjointPairing x p Z' _ hpp hZ'p,dotSwapActual (momentCoordinates x Z') (matrixAct D a)]
  rw [hpair]
  dsimp only [D,a,c,v] at *
  field_simp [ne_of_gt hH]

end
end HomogeneousRanders
