import HomogeneousRanders.ActualSU2SpatialMomentum

/-! Exact body support derivative: the actual body velocity is
its Euclidean homogeneous gradient, decomposed into the radial
support and spherical tangential gradient. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff

def su2BodyRightLinear (x : Vec (QIndex 1)) : Vec (Fin 3) →ₗ[ℝ] Vec (QIndex 1) where
  toFun := fun w => rightAct x (imag3 w)
  map_add' u v := by
    unfold rightAct
    funext ij
    rcases ij with ⟨i,j⟩
    fin_cases j <;> simp [imag3,toReal,Q4.mul,Pi.add_apply] <;> ring
  map_smul' a u := by
    unfold rightAct
    funext ij
    rcases ij with ⟨i,j⟩
    fin_cases j <;> simp [imag3,toReal,Q4.mul,Pi.smul_apply,smul_eq_mul] <;> ring

def su2BodyGrad (F : SphereMetric (QIndex 1)) (v : Vec (Fin 3)) : Vec (Fin 3) :=
  roundGradient (fderiv ℝ (bodySupport F) v)

def su2BodySphericalGrad (F : SphereMetric (QIndex 1)) (v : Vec (Fin 3)) : Vec (Fin 3) :=
  su2BodyGrad F v-(dot v (su2BodyGrad F v)) • v

theorem actualBodyRightSupportIdentity (F : SphereMetric (QIndex 1)) (hF : SpInvariant F)
    (x : Vec (QIndex 1)) (hx : OnSphere x) (v : Vec (Fin 3)) :
    support F.F x (rightAct x (imag3 v))=bodySupport F v := by
  have ht : Tangent x (rightAct x (imag3 v)) := by
    change dot x (rightAct x (imag3 v))=0
    rw [←qHermRealPart,qHermRightActionActual,qHermUnitFromSphere x hx,Q4.oneMul]
    rfl
  have h := su2BodySupportActual F hF x (rightAct x (imag3 v)) hx ht
  rw [getQ1RightAction,←Q4.mulAssoc,Q4.conjMulSelf,getQ1Norm,show dot x x=1 from hx] at h
  have h1 : Q4.scale 1 Q4.one=Q4.one := by apply Q4.extCoordinates <;> simp [Q4.scale,Q4.one]
  rw [h1,Q4.oneMul] at h
  have he : imagCoordinates (imag3 v)=v := by
    funext i
    fin_cases i <;> simp [imag3,imagCoordinates]
  rwa [he] at h

theorem actualSU2BodySupportSmooth (F : SphereMetric (QIndex 1)) (v : Vec (Fin 3))
    (hv : dot v v=1) :
    ContDiffAt ℝ ∞ (bodySupport F) v := by
  let x := baseX (by decide : 1≤1)
  let A := (su2BodyRightLinear x).toContinuousLinearMap
  have hx : OnSphere x := quaternionicBaseXUnit _
  have hT : Tangent x (A v) := by
    change dot x (rightAct x (imag3 v))=0
    rw [←qHermRealPart,qHermRightActionActual,qHermUnitFromSphere x hx,Q4.oneMul]
    rfl
  have hn : A v≠0 := by
    intro h
    have he := congrArg getQ1 h
    change Q4.mul (getQ1 x) (imag3 v)=getQ1 (0:Vec (QIndex 1)) at he
    rw [getQ1Base,Q4.oneMul] at he
    have hq : imag3 v=Q4.zero := by simpa [getQ1,fromReal,Q4.zero] using he
    have hnorm := congrArg Q4.sqNorm hq
    rw [imag3Norm,hv] at hnorm
    norm_num [Q4.sqNorm,Q4.ip,Q4.zero] at hnorm
  exact (actualAmbientSupportSmooth F x (A v) hx hT hn).comp v A.contDiff.contDiffAt

theorem actualSU2BodyVelocityGradient (F : SphereMetric (QIndex 1)) (hF : SpInvariant F)
    (x y : Vec (QIndex 1)) (hx : OnSphere x) (hy : Tangent x y) (hu : F.F x y=1) :
    let N := roundUnitMomentum F x y
    let V := Q4.mul (Q4.conj (getQ1 x)) (getQ1 N)
    let v := imagCoordinates V
    let Y := Q4.mul (Q4.conj (getQ1 x)) (getQ1 y)
    Q4.Imaginary V ∧ dot v v=1 ∧ Q4.Imaginary Y ∧
      imag3 (su2BodyGrad F v)=Y ∧
      dot v (su2BodyGrad F v)=bodySupport F v := by
  let N := roundUnitMomentum F x y
  let V := Q4.mul (Q4.conj (getQ1 x)) (getQ1 N)
  let v := imagCoordinates V
  let Y := Q4.mul (Q4.conj (getQ1 x)) (getQ1 y)
  have hX : Q4.sqNorm (getQ1 x)=1 := by rw [getQ1Norm]; exact hx
  have hXinv : Q4.mul (getQ1 x) (Q4.conj (getQ1 x))=Q4.one := by
    rw [Q4.mulConj,hX]
    apply Q4.extCoordinates <;> simp [Q4.scale,Q4.one]
  obtain ⟨hN,hN1,hDual⟩ := actualRoundUnitMomentumDualVelocity F x y hx hy hu
  have hVi : Q4.Imaginary V := by
    change (Q4.mul (Q4.conj (getQ1 x)) (getQ1 N)).r=0
    have hh : Q4.ip (getQ1 x) (getQ1 N)=0 := by rw [←getQ1Pairing]; exact hN
    simpa [Q4.mul,Q4.conj,Q4.ip] using hh
  have hV1 : Q4.sqNorm V=1 := by
    unfold V
    rw [Q4.sqNormMul,Q4.sqNormConj,hX,one_mul,getQ1Norm]
    exact hN1
  have hv : dot v v=1 := by rw [imagCoordinatesNorm V hVi,hV1]
  have hYi : Q4.Imaginary Y := by
    change (Q4.mul (Q4.conj (getQ1 x)) (getQ1 y)).r=0
    have hh : Q4.ip (getQ1 x) (getQ1 y)=0 := by rw [←getQ1Pairing]; exact hy
    simpa [Q4.mul,Q4.conj,Q4.ip] using hh
  let A := (su2BodyRightLinear x).toContinuousLinearMap
  have hAV : A v=N := by
    apply (Function.LeftInverse.injective putGetQ1)
    change getQ1 (rightAct x (imag3 v))=_
    rw [getQ1RightAction,imagCoordinatesInverse V hVi]
    unfold V
    rw [←Q4.mulAssoc,hXinv,Q4.oneMul]
  have hNne : N≠0 := by intro h; change dot N N=1 at hN1; rw [h] at hN1; simp [dot] at hN1
  have hd := (actualAmbientSupportSmooth F x N hx hN hNne).differentiableAt (by simp)
  have hb := (actualSU2BodySupportSmooth F v hv).differentiableAt (by simp)
  have he : (fun z => support F.F x (A z))=bodySupport F := by
    funext z
    exact actualBodyRightSupportIdentity F hF x hx z
  have hfd := hd.hasFDerivAt
  have hfd' : HasFDerivAt (fun z => support F.F x (A z))
      ((fderiv ℝ (support F.F x) N).comp A) v := by
    rw [←hAV] at hfd ⊢
    exact hfd.comp v A.hasFDerivAt
  rw [he] at hfd'
  have hmap := hb.hasFDerivAt.unique hfd'
  have hpair : ∀ u : Vec (Fin 3), dot u (su2BodyGrad F v)=dot u (imagCoordinates Y) := by
    intro u
    rw [dotSwapActual,show dot (su2BodyGrad F v) u=fderiv ℝ (bodySupport F) v u from
      roundGradientPairing _ _,hmap]
    change fderiv ℝ (support F.F x) N (A u)=_
    have hAu : Tangent x (A u) := by
      change dot x (rightAct x (imag3 u))=0
      rw [←qHermRealPart,qHermRightActionActual,qHermUnitFromSphere x hx,Q4.oneMul]
      rfl
    rw [hDual.2.2 (A u) hAu,getQ1Pairing]
    change Q4.ip (getQ1 y) (getQ1 (rightAct x (imag3 u)))=_
    rw [getQ1RightAction,←show Q4.mul (getQ1 x) Y=getQ1 y by
      unfold Y; rw [←Q4.mulAssoc,hXinv,Q4.oneMul],Q4.leftMulInner,hX,one_mul]
    rw [←imaginaryPairingCoordinates Y (imag3 u) hYi (imag3Imaginary u)]
    have hcoord : imagCoordinates (imag3 u)=u := by funext i; fin_cases i <;> simp [imagCoordinates,imag3]
    rw [hcoord,dotSwapActual]
  have hgrad : su2BodyGrad F v=imagCoordinates Y := by
    apply dotPairingExtensional
    intro u
    rw [dotSwapActual (su2BodyGrad F v) u,dotSwapActual (imagCoordinates Y) u,hpair]
  have hEuler : dot v (su2BodyGrad F v)=bodySupport F v := by
    rw [dotSwapActual,show dot (su2BodyGrad F v) v=fderiv ℝ (bodySupport F) v v from
      roundGradientPairing _ _,hmap]
    change fderiv ℝ (support F.F x) N (A v)=_
    rw [hAV,hDual.2.2 N hN,dotSwapActual y N]
    have hP := actualUnitMomentumLegendre F x y hx hy hu
    let R := roundLength (primalMomentum F x y)
    have hR : 0<R := roundLengthPositive _ (actualUnitMomentumNonzero F x y hx hy hu)
    have hpair := hP.2.2
    have hH := hP.2.1
    have hh := supportHomogeneousPositive F x (primalMomentum F x y) R⁻¹
      (inv_pos.mpr hR) hx hP.1 (actualUnitMomentumNonzero F x y hx hy hu)
    change support F.F x N=R⁻¹*support F.F x (primalMomentum F x y) at hh
    rw [hH,mul_one,su2BodySupportActual F hF x N hx hN] at hh
    change dot (R⁻¹ • primalMomentum F x y) y=_
    rw [dotSmulLeft,hpair,mul_one]
    exact hh.symm
  exact ⟨hVi,hv,hYi,by rw [hgrad,imagCoordinatesInverse Y hYi],hEuler⟩

end
end HomogeneousRanders
