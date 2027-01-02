import HomogeneousRanders.ActualSU2GramPencil

/-! The original physical Killing Gram and actual support
Hessian determinant are linked by the previously derived
inverse product, pointwise along the actual geodesic.
The real scalar pencil reciprocal integral therefore gives
the true orbitwise reciprocal-area inequality. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped Interval

def su2BodyDetAlong (F : SphereMetric (QIndex 1)) (γ : ℝ → Vec (QIndex 1))
    (n u w : Vec (Fin 3)) (t : ℝ) : ℝ :=
  let X := getQ1 (γ t)
  let N := mixedConjugation X n
  let U := mixedConjugation X u
  let W := mixedConjugation X w
  let B := su2BodyHessian F N
  B U U*B W W-B U W*B W U

def su2KillingGramDetAlong (F : SphereMetric (QIndex 1)) (γ : ℝ → Vec (QIndex 1))
    (u w : Vec (Fin 3)) (t : ℝ) : ℝ :=
  su2KillingGramAlong F γ u u t*su2KillingGramAlong F γ w w t-
    (su2KillingGramAlong F γ u w t)^2

theorem actualSU2DetProductPositive (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (γ : ℝ → Vec (QIndex 1)) (hγ : UnitGeodesic 3 F γ)
    (hγ0 : γ 0=baseX (by decide : 1≤1)) (n u w : Vec (Fin 3))
    (hn : dot n n=1) (hu : dot u u=1) (hw : dot w w=1)
    (huw : dot u w=0) (hnu : dot n u=0) (hnw : dot n w=0)
    (hor : su2BodyCross u w=n)
    (hN0 : roundUnitMomentum F (γ 0) (deriv γ 0)=su2BodyRightLinear (γ 0) n) :
    0<bodySupport F n ∧ ∀ t, 0<su2BodyDetAlong F γ n u w t ∧
      0<su2KillingGramDetAlong F γ u w t ∧
      Real.sqrt (su2BodyDetAlong F γ n u w t)=
        1/(bodySupport F n*Real.sqrt (su2KillingGramDetAlong F γ u w t)) := by
  let x := γ 0
  have hx : OnSphere x := (hγ.2.1 0).1
  have hn0 : n≠0 := by intro h;rw [h] at hn;simp [dot] at hn
  have hp := su2RightLinearTangent x hx n
  have hpn := su2RightLinearNonzero x hx n hn0
  have hH : 0<bodySupport F n := by
    rw [←actualBodyRightSupportIdentity F hF x hx n]
    exact supportPositiveAtTangent F x (su2BodyRightLinear x n) hx hp hpn
      (supportSetsBounded F x (su2BodyRightLinear x n) hx hp hpn (su2BodyRightLinear x n))
  refine ⟨hH,?_⟩
  intro t
  obtain ⟨_,hsym,hG⟩ := actualSU2KillingGramPositive F γ hγ u w hu hw huw t
  have hprod := actualSU2MovingGramProduct F hF hAtlas γ hγ hγ0 n u w
    hn hu hw huw hnu hnw hor hN0 t
  dsimp only at hprod hsym
  rw [←hsym] at hprod
  rw [←sq (su2KillingGramAlong F γ u w t)] at hprod
  change (bodySupport F n)^2*su2BodyDetAlong F γ n u w t*su2KillingGramDetAlong F γ u w t=1 at hprod
  change 0<su2KillingGramDetAlong F γ u w t at hG
  have hB : 0<su2BodyDetAlong F γ n u w t := by
    by_contra! h
    have h1 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (bodySupport F n)) h
    have h2 := mul_nonpos_of_nonpos_of_nonneg h1 hG.le
    linarith
  have hsB := Real.sqrt_pos.mpr hB
  have hsG := Real.sqrt_pos.mpr hG
  have he : (bodySupport F n*Real.sqrt (su2KillingGramDetAlong F γ u w t)*
      Real.sqrt (su2BodyDetAlong F γ n u w t))^2=1 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hB.le,Real.sq_sqrt hG.le]
    nlinarith
  have hpositive : 0<bodySupport F n*Real.sqrt (su2KillingGramDetAlong F γ u w t)*
      Real.sqrt (su2BodyDetAlong F γ n u w t) := by positivity
  have h1 : bodySupport F n*Real.sqrt (su2KillingGramDetAlong F γ u w t)*
      Real.sqrt (su2BodyDetAlong F γ n u w t)=1 := by
    have hh := sq_eq_sq_iff_eq_or_eq_neg.mp (show _^2=(1:ℝ)^2 by simpa using he)
    exact hh.resolve_right (by linarith)
  refine ⟨hB,hG,?_⟩
  apply (eq_div_iff (ne_of_gt (mul_pos hH hsG))).mpr
  linarith [show Real.sqrt (su2BodyDetAlong F γ n u w t)*
    (bodySupport F n*Real.sqrt (su2KillingGramDetAlong F γ u w t))=
    bodySupport F n*Real.sqrt (su2KillingGramDetAlong F γ u w t)*
      Real.sqrt (su2BodyDetAlong F γ n u w t) by ring]

theorem actualSU2OrbitAreaLowerFromGramPencil (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hflag : ScalarFlag 3 F)
    (γ : ℝ → Vec (QIndex 1)) (hγ : UnitGeodesic 3 F γ)
    (hγ0 : γ 0=baseX (by decide : 1≤1))
    (n u w : Vec (Fin 3)) (hn : dot n n=1) (hu : dot u u=1) (hw : dot w w=1)
    (huw : dot u w=0) (hnu : dot n u=0) (hnw : dot n w=0)
    (hor : su2BodyCross u w=n)
    (hN0 : roundUnitMomentum F (γ 0) (deriv γ 0)=su2BodyRightLinear (γ 0) n)
    (hT : FirstConjugateAt 3 F γ Real.pi) :
    let _H := bodySupport F n
    (1/Real.pi)*(∫ t in (0:ℝ)..Real.pi, Real.sqrt (su2BodyDetAlong F γ n u w t))≥1 := by
  let H := bodySupport F n
  let J := fun t => su2MovingKilling u (γ t)
  let K := fun t => su2MovingKilling w (γ t)
  let D := actualAmbientCovariant F γ J hγ hflag.1
  let E := actualAmbientCovariant F γ K hγ hflag.1
  have hJ : NormalJacobi 3 F γ J := actualSU2NormalKilling F hF hflag.1 γ hγ hγ0 n u hu hnu hN0
  have hK : NormalJacobi 3 F γ K := actualSU2NormalKilling F hF hflag.1 γ hγ hγ0 n w hw hnw hN0
  obtain ⟨κ,f,fp,g,gp,hκs,hf0,hfp0,hg0,hgp0,hgT,hgpT,hgpos,hf,hfp,hg,hgp,hW,hκ⟩ :=
    actualSU2FirstScalarFundamental F hF hflag γ hγ hγ0 n u hu hnu hN0 Real.pi hT
  obtain ⟨a,b,c,d,hD,hE⟩ := actualSU2InitialKillingDerivativeCoefficients F hF hflag.1 γ hγ hγ0
    n u w hn hu hw huw hnu hnw hor hN0
  let m := actualJacobiMetricPair F γ J J 0
  let l := actualJacobiMetricPair F γ J K 0
  let p := actualJacobiMetricPair F γ K K 0
  obtain ⟨hm,_,hdet⟩ := actualSU2KillingGramPositive F γ hγ u w hu hw huw 0
  change 0<m at hm
  change 0<m*p-l^2 at hdet
  obtain ⟨r,s,z,hr,hz,hm',hl',hp'⟩ := positiveGramCholesky m l p hm hdet
  obtain ⟨A,B,C,E',hA,hC,hB,hE'⟩ := conjugatedInitialJacobiCoefficients r s z a b c d hr hz
  let P := r*z
  have hP : 0<P := mul_pos hr hz
  have hGram := actualSU2GramPencilEntries F γ J K hγ hJ hK hflag.1 κ f fp g gp hκ
    hf0 hfp0 hg0 hgp0 hf hfp hg hgp hW a b c d hD hE
  have hGramEq : ∀ t, su2KillingGramDetAlong F γ u w t=
      (P*scalarAreaPencilDet f g A B C E' t)^2 := by
    intro t
    obtain ⟨e1,e2,e3⟩ := hGram t
    obtain ⟨h1,h2,h3⟩ := jacobiGramCholeskyEntryFormula m l p r s z a b c d A B C E'
      (f t) (g t) hm' hl' hp' hA hC hB hE'
    have he := jacobiGramCholeskyDeterminant r s z A B C E' (f t) (g t)
    change actualJacobiMetricPair F γ J J t*actualJacobiMetricPair F γ K K t-
      (actualJacobiMetricPair F γ J K t)^2=_
    rw [e1,e2,e3,←h1,←h2,←h3]
    exact he
  obtain ⟨hH,hprod⟩ := actualSU2DetProductPositive F hF hflag.1 γ hγ hγ0 n u w
    hn hu hw huw hnu hnw hor hN0
  have hPos := scalarPencilPositiveFromDetSquare f g A B C E' Real.pi P
    (continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt)
    (continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt)
    hf0 hg0 Real.pi_pos.le hP (su2KillingGramDetAlong F γ u w)
    (fun t _ => (hprod t).2.1) (fun t _ => hGramEq t)
  have hω := actualSU2KillingWronskianAmbient F hF hflag.1 γ hγ hγ0 n u w hn hu hw hnu hnw hor hN0 0
  change D 0 = a • J 0+c • K 0 at hD
  change E 0 = b • J 0+d • K 0 at hE
  change actualJacobiMetricPair F γ D K 0 - actualJacobiMetricPair F γ J E 0 = -2/H at hω
  have hpairD : actualJacobiMetricPair F γ D K 0=a*l+c*p := by
    unfold actualJacobiMetricPair
    rw [hD]
    unfold fibreHessian
    rw [map_add,map_smul,map_smul,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
    rfl
  have hpairE : actualJacobiMetricPair F γ J E 0=b*m+d*l := by
    unfold actualJacobiMetricPair
    rw [hE]
    unfold fibreHessian
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    rfl
  rw [hpairD,hpairE] at hω
  have hω' := initialJacobiWronskianCholesky m l p r s z a b c d A B C E' hm' hl' hp' hA hC hB hE'
  have hskew : P*(C-B)= -2/H := by
    change r*z*(C-B)= -2/H
    nlinarith
  have hArea := scalarAreaPencilIntegralLowerEstimate f g fp gp A B C E' P hP
    hf hg (by rw [hf0];norm_num) hg0 hgT hgpT hgpos hW hPos
  rw [hskew,abs_div,abs_neg,abs_of_pos (show 0<(2:ℝ) by norm_num),abs_of_pos hH] at hArea
  have hArea' : H≤(1/Real.pi)*(∫ t in (0:ℝ)..Real.pi,
      1/(P*scalarAreaPencilDet f g A B C E' t)) := by
    have he : 2/(2/H)=H := by field_simp [ne_of_gt hH]
    rw [he] at hArea
    exact hArea
  have hEq : ∀ t∈Set.Icc (0:ℝ) Real.pi,
      Real.sqrt (su2BodyDetAlong F γ n u w t)=
      H⁻¹*(1/(P*scalarAreaPencilDet f g A B C E' t)) := by
    intro t ht
    rw [(hprod t).2.2,hGramEq t,Real.sqrt_sq_eq_abs,abs_of_pos (mul_pos hP (hPos t ht))]
    simp [H,one_div,mul_inv_rev,mul_comm]
  have hPhi : (∫ t in (0:ℝ)..Real.pi, Real.sqrt (su2BodyDetAlong F γ n u w t))=
      ∫ t in (0:ℝ)..Real.pi, H⁻¹*(1/(P*scalarAreaPencilDet f g A B C E' t)) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le Real.pi_pos.le]
    exact hEq
  rw [hPhi,intervalIntegral.integral_const_mul]
  calc
    1 = H⁻¹*H := (inv_mul_cancel₀ (ne_of_gt hH)).symm
    _ ≤ H⁻¹*((1/Real.pi)*(∫ t in (0:ℝ)..Real.pi,
          1/(P*scalarAreaPencilDet f g A B C E' t))) :=
      mul_le_mul_of_nonneg_left hArea' (inv_nonneg.mpr hH.le)
    _ = _ := by ring

end
end HomogeneousRanders
