import HomogeneousRanders.ActualMixedHamiltonMomentum

/-! Actual conservation of the cotangent radius and normalized
quaternionic moment. These identities are first established at
every genuine mixed state, then the mixed region is invariant
by the clopen argument. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators ContDiff

theorem realQuaternionCoordinateDerivative {k : ℕ}
    (γ : ℝ → Vec (QIndex k)) (y : Vec (QIndex k)) (t : ℝ)
    (hγ : HasDerivAt γ y t) (i : Fin k) :
    HasQDerivAt (fun r => fromReal (γ r) i) (fromReal y i) t := by
  exact ⟨(ContinuousLinearMap.proj (i,0) : Vec (QIndex k) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hγ,
    (ContinuousLinearMap.proj (i,1) : Vec (QIndex k) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hγ,
    (ContinuousLinearMap.proj (i,2) : Vec (QIndex k) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hγ,
    (ContinuousLinearMap.proj (i,3) : Vec (QIndex k) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hγ⟩

theorem qHermCurveDerivativeActual {k : ℕ}
    (x p : ℝ → Vec (QIndex k)) (u w : Vec (QIndex k)) (t : ℝ)
    (hx : HasDerivAt x u t) (hp : HasDerivAt p w t) :
    HasQDerivAt (fun r => qHerm (fromReal (x r)) (fromReal (p r)))
      (Q4.add (qHerm (fromReal u) (fromReal (p t)))
        (qHerm (fromReal (x t)) (fromReal w))) t := by
  have h := fun i => qDerivativeMul (fun r => Q4.conj (fromReal (x r) i))
    (fun r => fromReal (p r) i) _ _ t
    (qDerivativeConj _ _ t (realQuaternionCoordinateDerivative x u t hx i))
    (realQuaternionCoordinateDerivative p w t hp i)
  refine ⟨?_,?_,?_,?_⟩
  · simpa [qHerm,qSum,Q4.add,Finset.sum_add_distrib] using
      (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => (h i).1))
  · simpa [qHerm,qSum,Q4.add,Finset.sum_add_distrib] using
      (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => (h i).2.1))
  · simpa [qHerm,qSum,Q4.add,Finset.sum_add_distrib] using
      (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => (h i).2.2.1))
  · simpa [qHerm,qSum,Q4.add,Finset.sum_add_distrib] using
      (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => (h i).2.2.2))

theorem qHermScaleRealLeft {k : ℕ} (x y : Vec (QIndex k)) (a : ℝ) :
    qHerm (fromReal (a • x)) (fromReal y)=Q4.scale a (qHerm (fromReal x) (fromReal y)) := by
  rw [fromRealScale,qHermScaleLeft]

theorem actualMixedConservedRates {k : ℕ}
    (hk : 2≤k) (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (n : ℕ) (hAtlas : HasAtlas (ι:=QIndex k) n)
    (γ : ℝ → Vec (QIndex k)) (hγ : UnitGeodesic n F γ) (t : ℝ)
    (hinside : let p := primalMomentum F (γ t) (deriv γ t)
      dot ((roundLength p)⁻¹ • momentCoordinates (γ t) p)
          ((roundLength p)⁻¹ • momentCoordinates (γ t) p)<1) :
    let P := fun r => primalMomentum F (γ r) (deriv γ r)
    let R := fun r => roundLength (P r)
    let M := fun r => qHerm (fromReal (γ r)) (fromReal (P r))
    let v := (R t)⁻¹ • momentCoordinates (γ t) (P t)
    let ζ := imag3 (phiGrad hk F v)
    HasDerivAt R 0 t ∧
      HasQDerivAt M (Q4.sub (Q4.mul (M t) ζ) (Q4.mul ζ (M t))) t ∧
      HasDerivAt (fun r => dot ((R r)⁻¹ • momentCoordinates (γ r) (P r))
        ((R r)⁻¹ • momentCoordinates (γ r) (P r))) 0 t := by
  let P := fun r => primalMomentum F (γ r) (deriv γ r)
  let R := fun r => roundLength (P r)
  let M := fun r => qHerm (fromReal (γ r)) (fromReal (P r))
  let v := (R t)⁻¹ • momentCoordinates (γ t) (P t)
  let c := phiC hk F v
  let ζ := imag3 (phiGrad hk F v)
  obtain ⟨hx,hy,hu⟩ := hγ.2.1 t
  have hp : Tangent (γ t) (P t) := (actualUnitMomentumLegendre F _ _ hx hy hu).1
  have hpn : P t≠0 := actualUnitMomentumNonzero F _ _ hx hy hu
  have hR : 0<R t := roundLengthPositive _ hpn
  have hζ : Q4.Imaginary ζ := imag3Imaginary _
  have hY := actualMixedUnitVelocityFormula hk F hF (γ t) (deriv γ t) hx hy hu hinside
  have hP := actualMixedUnitMomentumFormula hk F hF n hAtlas γ hγ t hinside
  change deriv γ t=(c/R t) • P t+rightAct (γ t) ζ at hY
  change deriv P t=(-c*R t) • γ t+rightAct (P t) ζ at hP
  have hgd := (hγ.1.differentiable (by simp) t).hasDerivAt
  have hpd := ((actualPrimalMomentumAlongGeodesic F γ hγ).differentiable (by simp) t).hasDerivAt
  rw [hY] at hgd
  rw [hP] at hpd
  have hzeta : dot (P t) (rightAct (P t) ζ)=0 := by
    have h := rightActSkewActual (P t) (P t) ζ hζ
    rw [dotSwapActual (rightAct (P t) ζ) (P t)] at h
    linarith
  have hdot := dotCurveDerivativeActual P P t _ _ hpd hpd
  have hdot0 : HasDerivAt (fun r => dot (P r) (P r)) 0 t := by
    convert hdot using 1
    simp only [dotAddLeft,dotAddRight,dotSmulLeft,dotSmulRight,dotSwapActual (P t) (γ t),
      show dot (γ t) (P t)=0 from hp,hzeta,mul_zero,zero_add,add_zero]
    rw [dotSwapActual (rightAct (P t) ζ) (P t),hzeta]
  have hRd : HasDerivAt R 0 t := by
    have h := hdot0.sqrt (ne_of_gt (roundDotSelfPositive _ hpn))
    simpa [R,roundLength] using h
  have hMd := qHermCurveDerivativeActual γ P _ _ t hgd hpd
  have hMder : HasQDerivAt M (Q4.sub (Q4.mul (M t) ζ) (Q4.mul ζ (M t))) t := by
    have hA : qHerm (fromReal (P t)) (fromReal (P t))=Q4.scale ((R t)^2) Q4.one := by
      rw [qHermSelfActual]
      have hR2 : (R t)^2=dot (P t) (P t) := Real.sq_sqrt (roundDotSelfNonneg _)
      rw [hR2]
      rfl
    have hB := qHermUnitFromSphere (γ t) hx
    rw [qHermAddRealLeft,qHermScaleRealLeft,qHermLeftRightActionActual,
      qHermAddRealRight,qHermScaleRealRight,qHermRightActionActual] at hMd
    exact (qMomentCommutatorAlgebra (M t) ζ _ _ c (R t) hA hB (ne_of_gt hR) hζ) ▸ hMd
  have hnorm := qDerivativeNormSquare M _ t hMder
  have hzero : 2*Q4.ip (M t) (Q4.sub (Q4.mul (M t) ζ) (Q4.mul ζ (M t)))=0 := by
    simp only [Q4.ip,Q4.mul,Q4.sub,Q4.add,Q4.neg]
    ring
  have hMnorm : HasDerivAt (fun r => Q4.sqNorm (M r)) 0 t := by rwa [hzero] at hnorm
  have hratio := hMnorm.div (hRd.pow 2) (pow_ne_zero _ (ne_of_gt hR))
  have he : (fun r => dot ((R r)⁻¹ • momentCoordinates (γ r) (P r))
      ((R r)⁻¹ • momentCoordinates (γ r) (P r)))=
      (fun r => Q4.sqNorm (M r)/(R r)^2) := by
    funext r
    rw [dotSmulLeft,dotSmulRight]
    have hm : Q4.Imaginary (M r) := qMomentImaginary _ _
      (actualUnitMomentumLegendre F _ _ (hγ.2.1 r).1 (hγ.2.1 r).2.1 (hγ.2.1 r).2.2).1
    change (R r)⁻¹*((R r)⁻¹*dot (imagCoordinates (M r)) (imagCoordinates (M r)))=_
    rw [imagCoordinatesNorm _ hm,div_eq_mul_inv,←inv_pow]
    ring
  refine ⟨hRd,hMder,?_⟩
  rw [he]
  simpa using hratio

end
end HomogeneousRanders
