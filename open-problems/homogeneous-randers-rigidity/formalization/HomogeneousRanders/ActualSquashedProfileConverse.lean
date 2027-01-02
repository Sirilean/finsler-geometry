import HomogeneousRanders.ActualMixedFlagTraceFree
import HomogeneousRanders.ActualMixedSquashedCoefficients

/-! The converse direction of the local test: directly differentiate
the actual ellipsoidal support profile on the open momentum ball.
The small Hessian residual then identifies D=dI by the genuine
invertibility already proved from primal strong convexity. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped ContDiff
private theorem squashedPair (v : Vec (Fin 3)) (i : Fin 3) : dot (localBasis i) v = v i := by simp [dot,localBasis,ite_mul]

theorem actualSquashedRadialPositive (a τ s : ℝ) (ha : 0<a) (haτ : 0<a+τ)
    (hs : 0≤s) (hs1 : s<1) : 0<a+τ*s := by
  calc
    0<a*(1-s)+(a+τ)*s :=
      add_pos_of_pos_of_nonneg (mul_pos ha (sub_pos.mpr hs1)) (mul_nonneg haτ.le hs)
    _=_ := by ring

theorem actualSquashedProfileGradient {k : ℕ} (hk : 2≤k) (F : SphereMetric (QIndex k))
    (a τ : ℝ) (ha : 0<a) (haτ : 0<a+τ) (w : Vec (Fin 3))
    (hφ : ∀ v : Vec (Fin 3),dot v v<1→
      phiFromSupport hk F v=Real.sqrt (a+τ*dot v v)+dot w v)
    (v : Vec (Fin 3)) (hv : dot v v<1) :
    phiGrad hk F v=w+(τ/Real.sqrt (a+τ*dot v v)) • v := by
  let ψ := Real.sqrt (a+τ*dot v v)
  have hpos := actualSquashedRadialPositive a τ (dot v v) ha haτ (roundDotSelfNonneg v) hv
  have hψ : 0<ψ := Real.sqrt_pos.mpr hpos
  funext i
  let e := localBasis i
  let l := fun t : ℝ=>v+t • e
  have hl : HasDerivAt l e 0 := by simpa [l] using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add v
  have hl0 : l 0=v := by simp [l]
  have hnear : ∀ᶠ t in nhds (0:ℝ),dot (l t) (l t)<1 := by
    have hc : Continuous l := by unfold l;fun_prop
    exact ((selfDotContinuous.comp hc).continuousAt (x := (0:ℝ))).eventually (gt_mem_nhds (show ((fun y => dot y y) ∘ l) 0 < 1 by simpa [hl0] using hv))
  have hD := ((mixedProfileSmoothAt hk F v hv).differentiableAt (by simp)).hasFDerivAt
  rw [←hl0] at hD
  have hleft := hD.comp_hasDerivAt 0 hl
  have hq := affineDotDerivative v v e e
  rw [dotSwapActual e v] at hq
  have hs := (hq.const_mul τ).const_add a
  have hroot := hs.sqrt (by simpa [l] using hpos.ne')
  have hd := (dotCLM w).hasFDerivAt.comp_hasDerivAt 0 hl
  have hright : HasDerivAt (fun t=>Real.sqrt (a+τ*dot (l t) (l t))+dot w (l t))
      ((τ/ψ)*v i+w i) 0 := by
    convert hroot.add hd using 1
    simp only [zero_smul,add_zero,dotCLM_apply]
    rw [show dot e w=w i from squashedPair _ _,show dot v e=v i from (dotSwapActual v e).trans (squashedPair _ _)]
    unfold ψ; ring
  have heq : (fun t=>phiFromSupport hk F (l t))=ᶠ[nhds 0]
      (fun t=>Real.sqrt (a+τ*dot (l t) (l t))+dot w (l t)) := by
    filter_upwards [hnear] with t ht
    exact hφ _ ht
  have hh := hleft.unique (hright.congr_of_eventuallyEq heq)
  rw [hl0] at hh
  change phiGrad hk F v i=_ at hh
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [hh]
  ring

theorem actualSquashedProfileHessianAction {k : ℕ} (hk : 2≤k) (F : SphereMetric (QIndex k))
    (a τ : ℝ) (ha : 0<a) (haτ : 0<a+τ) (w : Vec (Fin 3))
    (hφ : ∀ v : Vec (Fin 3),dot v v<1→
      phiFromSupport hk F v=Real.sqrt (a+τ*dot v v)+dot w v)
    (v z : Vec (Fin 3)) (hv : dot v v<1) :
    let ψ := Real.sqrt (a+τ*dot v v)
    matrixAct (phiHess hk F v) z=(τ/ψ) • z-(τ^2/ψ^3*dot v z) • v := by
  let ψ := Real.sqrt (a+τ*dot v v)
  have hpos := actualSquashedRadialPositive a τ (dot v v) ha haτ (roundDotSelfNonneg v) hv
  have hψ : 0<ψ := Real.sqrt_pos.mpr hpos
  have hEntry : ∀ i j,phiHess hk F v i j=
      (τ/ψ)*localBasis j i-(τ^2/ψ^3*v j)*v i := by
    intro i j
    let e := localBasis j
    let l := fun t : ℝ=>v+t • e
    have hl : HasDerivAt l e 0 := by simpa [l] using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add v
    have hl0 : l 0=v := by simp [l]
    have hnear : ∀ᶠ t in nhds (0:ℝ),dot (l t) (l t)<1 := by
      have hc : Continuous l := by unfold l;fun_prop
      exact ((selfDotContinuous.comp hc).continuousAt (x := (0:ℝ))).eventually (gt_mem_nhds (show ((fun y => dot y y) ∘ l) 0 < 1 by simpa [hl0] using hv))
    have hd := ((mixedProfileSmoothAt hk F v hv).fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)).hasFDerivAt
    rw [←hl0] at hd
    have hleft : HasDerivAt (fun t => phiGrad hk F (l t) i) (fderiv ℝ (fderiv ℝ (phiFromSupport hk F)) v e (localBasis i)) 0 := by
      simpa [phiGrad,hl0] using (hd.comp_hasDerivAt 0 hl).clm_apply (hasDerivAt_const (0:ℝ) (localBasis i))
    have hq := affineDotDerivative v v e e
    rw [dotSwapActual e v] at hq
    have hroot := ((hq.const_mul τ).const_add a).sqrt (by simpa [l] using hpos.ne')
    have hdiv := (hroot.inv (by simpa [l,ψ] using hψ.ne')).const_mul τ
    have hcoord := (ContinuousLinearMap.proj i : Vec (Fin 3)→L[ℝ]ℝ).hasFDerivAt.comp_hasDerivAt 0 hl
    have hright : HasDerivAt (fun t=>w i+(τ/Real.sqrt (a+τ*dot (l t) (l t)))*(l t i))
        ((τ/ψ)*e i-(τ^2/ψ^3*v j)*v i) 0 := by
      convert (hdiv.mul hcoord).const_add (w i) using 1
      simp only [Function.comp_apply,hl0,ContinuousLinearMap.proj_apply,Pi.inv_apply,zero_smul,add_zero]
      rw [dotSwapActual v e,show dot e v = v j from squashedPair _ _]
      unfold ψ at *
      field_simp [hψ.ne']
      ring
    have heq : (fun t=>phiGrad hk F (l t) i)=ᶠ[nhds 0]
        (fun t=>w i+(τ/Real.sqrt (a+τ*dot (l t) (l t)))*(l t i)) := by
      filter_upwards [hnear] with t ht
      exact congrFun (actualSquashedProfileGradient hk F a τ ha haτ w hφ (l t) ht) i
    have hh := hleft.unique (hright.congr_of_eventuallyEq heq)
    rw [phiHessEntry hk F v hv]
    exact hh
  funext i
  unfold matrixAct
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  simp_rw [hEntry,sub_mul,Finset.sum_sub_distrib]
  simp_rw [mul_assoc (τ/ψ) (localBasis _ i)]
  rw [←Finset.mul_sum]
  have hb : ∑ j : Fin 3,localBasis j i*z j=z i := by simp [localBasis,ite_mul]
  rw [hb,show dot v z = ∑ j,v j*z j from rfl]
  rw [Finset.mul_sum,Finset.sum_mul]
  apply congrArg (fun x=>τ/ψ*z i-x)
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem actualSquashedProfileCorrection {k : ℕ} (hk : 2≤k) (F : SphereMetric (QIndex k))
    (hF : SpInvariant F) (a τ : ℝ) (ha : 0<a) (haτ : 0<a+τ) (w : Vec (Fin 3))
    (hφ : ∀ v : Vec (Fin 3),dot v v<1→
      phiFromSupport hk F v=Real.sqrt (a+τ*dot v v)+dot w v)
    (v : Vec (Fin 3)) (hv : dot v v<1) :
    let ψ := Real.sqrt (a+τ*dot v v)
    phiC hk F v=a/ψ ∧ mixedD hk F v=(-τ*ψ/(a*(a+τ))) • (1:Matrix (Fin 3) (Fin 3) ℝ) := by
  let ψ := Real.sqrt (a+τ*dot v v)
  let Q := phiHess hk F v
  let c := phiC hk F v
  let d := -τ*ψ/(a*(a+τ))
  let D := mixedD hk F v
  let A := c • (1:Matrix (Fin 3) (Fin 3) ℝ)+Q*mixedM v
  have hpos := actualSquashedRadialPositive a τ (dot v v) ha haτ (roundDotSelfNonneg v) hv
  have hψ : 0<ψ := Real.sqrt_pos.mpr hpos
  have hψ2 : ψ^2=a+τ*dot v v := Real.sq_sqrt hpos.le
  have hc : c=a/ψ := by
    unfold c phiC
    rw [hφ v hv,actualSquashedProfileGradient hk F a τ ha haτ w hφ v hv,
      dotAddRight,dotSmulRight,dotSwapActual w v]
    change ψ+dot v w-(dot v w+τ/ψ*dot v v)=_
    field_simp [hψ.ne']
    nlinarith
  have hQ : ∀ z,matrixAct Q z=(τ/ψ) • z-(τ^2/ψ^3*dot v z) • v :=
    fun z=>actualSquashedProfileHessianAction hk F a τ ha haτ w hφ v z hv
  have hcoef1 : c*d+d*(τ/ψ)=(-c⁻¹)*(τ/ψ) := by
    rw [hc]
    unfold d
    field_simp [ha.ne',haτ.ne',hψ.ne']; ring
  have hsum : ψ^2+τ*(1-dot v v)=a+τ := by linarith
  have hcoef2 : -d*(τ/ψ+τ^2/ψ^3*(1-dot v v))=c⁻¹*(τ^2/ψ^3) := by
    rw [hc]
    unfold d
    calc
      _=τ^2*(ψ^2+τ*(1-dot v v))/(a*(a+τ)*ψ^2) := by
        field_simp [ha.ne',haτ.ne',hψ.ne']
      _=_ := by rw [hsum];field_simp [ha.ne',haτ.ne',hψ.ne']
  have htrial : ∀ z,matrixAct A (d • z)=(-c⁻¹) • matrixAct Q z := by
    intro z
    have hM : matrixAct (mixedM v) (d • z)=d • z-(d*dot v z) • v := by
      rw [mixedMatrixMAct,dotSmulRight]
    have hDot : dot v (d • z-(d*dot v z) • v)=d*dot v z*(1-dot v v) := by
      rw [dotSubRight,dotSmulRight,dotSmulRight]
      ring
    unfold A
    rw [matrixActAddMatrices,matrixActSmulActual,matrixActOne,matrixActMulActual,hM,hQ,hDot,hQ]
    funext i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    calc
      _=(c*d+d*(τ/ψ))*z i+(-d*(τ/ψ+τ^2/ψ^3*(1-dot v v)))*dot v z*v i := by ring
      _=_ := by rw [hcoef1,hcoef2];ring
  have hactual : ∀ z,matrixAct A (matrixAct D z)=(-c⁻¹) • matrixAct Q z := by
    intro z
    have h := mixedDResidualApplyActual hk F hF v z hv
    unfold A
    rw [matrixActAddMatrices,matrixActSmulActual,matrixActOne,matrixActMulActual]
    have he : c • matrixAct D z+matrixAct Q (matrixAct (mixedM v) (matrixAct D z))=
      -(c⁻¹ • matrixAct Q z) := by
      apply eq_neg_of_add_eq_zero_left
      simpa [add_assoc,add_left_comm,add_comm] using h
    rw [he,neg_smul]
  have hDz : ∀ z,matrixAct D z=d • z := by
    intro z
    have hzero : matrixAct A (matrixAct D z-d • z)=0 := by
      rw [matrixActSubVector,hactual,htrial,sub_self]
    exact sub_eq_zero.mp (actualMixedSmallMatrixKernel hk F hF v _ hv hzero)
  refine ⟨hc,?_⟩
  ext i j
  have he := congrFun (hDz (localBasis j)) i
  simpa [D,d,ψ,matrixAct,localBasis,Matrix.one_apply,Pi.smul_apply,smul_eq_mul,ite_mul,mul_ite,Finset.sum_ite_eq'] using he

end
end HomogeneousRanders
