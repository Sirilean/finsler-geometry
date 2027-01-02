import HomogeneousRanders.RankOneSpGenerators

/-! The actual cotangent momentum equation from the genuine
left Sp Noether quantities. Rank-one imaginary generators
separate tangent vectors; right multiplication itself is not
assumed to be an F-isometry. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators

theorem dotCurveDerivativeActual {ι : Type*} [Fintype ι]
    (u w : ℝ → Vec ι) (t : ℝ) (ud wd : Vec ι)
    (hu : HasDerivAt u ud t) (hw : HasDerivAt w wd t) :
    HasDerivAt (fun r => dot (u r) (w r))
      (dot ud (w t)+dot (u t) wd) t := by
  have hui : ∀ i, HasDerivAt (fun r => u r i) (ud i) t :=
    fun i => (ContinuousLinearMap.proj i : Vec ι →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hu
  have hwi : ∀ i, HasDerivAt (fun r => w r i) (wd i) t :=
    fun i => (ContinuousLinearMap.proj i : Vec ι →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hw
  have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => (hui i).mul (hwi i))
  simpa [dot,Finset.sum_add_distrib] using h

theorem actualPrimalMomentumAlongGeodesic {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (γ : ℝ → Vec ι) (hγ : UnitGeodesic n F γ) :
    ContDiff ℝ ∞ (fun t => primalMomentum F (γ t) (deriv γ t)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  obtain ⟨hx,hy,hu⟩ := hγ.2.1 t
  have hne : deriv γ t≠0 := by
    intro h
    rw [h,F.zero _ hx] at hu
    norm_num at hu
  exact (actualMomentumJointSmooth F (γ t) (deriv γ t) hx hy hne).comp t
    (hγ.1.contDiffAt.prodMk ((contDiff_infty_iff_deriv.mp hγ.1).2).contDiffAt)

theorem actualRankOneFieldDerivative {k : ℕ}
    (e : QVec k) (ξ : Q4) (γ : ℝ → Vec (QIndex k)) (t : ℝ)
    (hγ : HasDerivAt γ (deriv γ t) t) :
    HasDerivAt (fun r => qIsotropyField e ξ (γ r))
      (qIsotropyField e ξ (deriv γ t)) t := by
  let A := (spLinear (qIsotropyMatrix e ξ)).toContinuousLinearMap
  have hd := A.hasFDerivAt.comp_hasDerivAt t hγ
  have he : (fun r => A (γ r))=(fun r => qIsotropyField e ξ (γ r)) :=
    funext (fun r => qIsotropyMatrixAction e ξ (γ r))
  unfold Function.comp at hd
  rw [he,show A (deriv γ t)=qIsotropyField e ξ (deriv γ t) from
    qIsotropyMatrixAction e ξ (deriv γ t)] at hd
  exact hd

theorem actualMixedUnitMomentumFormula {k : ℕ}
    (hk : 2≤k) (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (n : ℕ) (hAtlas : HasAtlas (ι:=QIndex k) n)
    (γ : ℝ → Vec (QIndex k)) (hγ : UnitGeodesic n F γ) (t : ℝ)
    (hinside : let p := primalMomentum F (γ t) (deriv γ t)
      dot ((roundLength p)⁻¹ • momentCoordinates (γ t) p)
          ((roundLength p)⁻¹ • momentCoordinates (γ t) p)<1) :
    let P := fun r => primalMomentum F (γ r) (deriv γ r)
    let x := γ t
    let p := P t
    let R := roundLength p
    let v := R⁻¹ • momentCoordinates x p
    let c := phiC hk F v
    let ζ := imag3 (phiGrad hk F v)
    deriv P t=(-c*R) • x+rightAct p ζ := by
  let P := fun r => primalMomentum F (γ r) (deriv γ r)
  let x := γ t
  let y := deriv γ t
  let p := P t
  let R := roundLength p
  let v := R⁻¹ • momentCoordinates x p
  let c := phiC hk F v
  let ζ := imag3 (phiGrad hk F v)
  let w := deriv P t-((-c*R) • x+rightAct p ζ)
  obtain ⟨hx,hy,hu⟩ := hγ.2.1 t
  have hp : Tangent x p := (actualUnitMomentumLegendre F x y hx hy hu).1
  have hpne : p≠0 := actualUnitMomentumNonzero F x y hx hy hu
  have hR : 0<R := roundLengthPositive p hpne
  have hR2 : R^2=dot p p := Real.sq_sqrt (roundDotSelfNonneg p)
  have hζ : Q4.Imaginary ζ := imag3Imaginary _
  have hY : y=(c/R) • p+rightAct x ζ :=
    actualMixedUnitVelocityFormula hk F hF x y hx hy hu hinside
  have hgd : HasDerivAt γ y t := (hγ.1.differentiable (by simp) t).hasDerivAt
  have hpd : HasDerivAt P (deriv P t) t :=
    ((actualPrimalMomentumAlongGeodesic F γ hγ).differentiable (by simp) t).hasDerivAt
  have htan : (fun r => dot (γ r) (P r))=fun _ => 0 := by
    funext r
    obtain ⟨hr,hs,ht⟩ := hγ.2.1 r
    exact (actualUnitMomentumLegendre F _ _ hr hs ht).1
  have hrel := dotCurveDerivativeActual γ P t y (deriv P t) hgd hpd
  rw [htan] at hrel
  have hrel' := hrel.unique (hasDerivAt_const t (0:ℝ))
  have hw : Tangent x w := by
    change dot x (deriv P t-((-c*R) • x+rightAct p ζ))=0
    rw [dotSubRight,dotAddRight,dotSmulRight,show dot x x=1 from hx]
    have hyy : dot y p=(c/R)*dot p p-dot x (rightAct p ζ) := by
      rw [hY,dotAddLeft,dotSmulLeft,rightActSkewActual x p ζ hζ]
      ring
    change dot y p+dot x (deriv P t)=0 at hrel'
    rw [hyy,←hR2] at hrel'
    have hcr : c/R*R^2=c*R := by field_simp [ne_of_gt hR]
    rw [hcr] at hrel'
    linarith
  have htest : ∀ e : QVec k, qHerm e e=Q4.one → ∀ ξ,
      Q4.Imaginary ξ → Q4.sqNorm ξ=1 → dot w (qIsotropyField e ξ x)=0 := by
    intro e he ξ hξ hξ1
    let J := fun r => qIsotropyField e ξ (γ r)
    have hJd := actualRankOneFieldDerivative e ξ γ t hgd
    have hd := dotCurveDerivativeActual P J t (deriv P t) (qIsotropyField e ξ y) hpd hJd
    have hno := quaternionicKillingMomentumDerivative F hF n hAtlas e he ξ hξ hξ1 γ hγ t
    have heq : (fun r => dot (P r) (J r))=
        (fun r => fderiv ℝ (energy F.F (γ r)) (deriv γ r) (J r)) := by
      funext r
      exact primalMomentumPairing F (γ r) (deriv γ r) (J r) (hγ.2.1 r).1
        (qIsotropyFieldTangent e ξ hξ (γ r))
    rw [heq] at hd
    have hh := hd.unique hno
    have hskew := rankOneSpGeneratorSkew e ξ hξ p p
    rw [dotSwapActual (qIsotropyField e ξ p) p] at hskew
    have hpp : dot p (qIsotropyField e ξ p)=0 := by linarith
    have hfield : qIsotropyField e ξ y=(c/R) • qIsotropyField e ξ p+
        rightAct (qIsotropyField e ξ x) ζ := by
      let T := (spLinear (qIsotropyMatrix e ξ)).toContinuousLinearMap
      have hT : ∀ z, T z=qIsotropyField e ξ z := qIsotropyMatrixAction e ξ
      rw [←hT y,←hT p,←rankOneSpGeneratorRightCommutes e ξ ζ x,←hT (rightAct x ζ),
        hY,map_add,map_smul]
    have hpair : dot p (qIsotropyField e ξ y)= -dot (rightAct p ζ) (qIsotropyField e ξ x) := by
      rw [hfield,dotAddRight,dotSmulRight,hpp,mul_zero,zero_add,
        rightActSkewActual p (qIsotropyField e ξ x) ζ hζ]
      ring
    change dot (deriv P t) (qIsotropyField e ξ x)+dot p (qIsotropyField e ξ y)=0 at hh
    rw [hpair] at hh
    change dot (deriv P t-((-c*R) • x+rightAct p ζ)) (qIsotropyField e ξ x)=0
    rw [dotSubLeft,dotAddLeft,dotSmulLeft,show dot x (qIsotropyField e ξ x)=0 from
      qIsotropyFieldTangent e ξ hξ x,mul_zero,zero_add]
    linarith
  exact sub_eq_zero.mp (allRankOneSpGeneratorTangentTest x w hx hw htest)

end
end HomogeneousRanders
