import HomogeneousRanders.MixedSmallTime

/-!
# Exact missing geometric bridge to mixed D scalarity

The scalar-curvature argument needs actual geodesic existence and
normal Killing-Jacobi transport for the constructed isotropy group.
The named propositions below isolate those geometric obligations.
Once proved, the following theorem supplies the entire original
MixedDScalarGoal by the now-derived initial moment, Gram identity,
small-time nonzero b, scalar matrix transfer and closed limit.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology

/-- Existence for the actual canonical geodesic equation. This is
not yet a theorem; compactness/completeness and local ODE theory
must supply it. -/
def ActualUnitGeodesicExistenceGoal : Prop :=
  ∀ k : ℕ, 2≤k → ∀ F : SphereMetric (QIndex k),
    ScalarFlag (4*k-1) F →
    ∀ x y, OnSphere x → Tangent x y → F.F x y=1 →
      ∃ γ, UnitGeodesic (4*k-1) F γ ∧ γ 0=x ∧ deriv γ 0=y

/-- The missing canonical normal Jacobi theorem in its exact use:
the original isotropy Killing fields are normal and in an actual
parallel frame share one scalar Jacobi solution, yielding a scalar
Gram. This proposition is not asserted as a theorem. -/
def ActualIsotropyJacobiTransportGoal : Prop :=
  ∀ k : ℕ, 2≤k → ∀ F : SphereMetric (QIndex k),
    SpInvariant F → ScalarFlag (4*k-1) F →
    ∀ γ x p e y v, UnitGeodesic (4*k-1) F γ →
      OnSphere x → Tangent x p → dot p p=1 →
      qHerm (fromReal x) (fromReal e)=Q4.zero →
      qHerm (fromReal e) (fromReal e)=Q4.one →
      DualVelocity F x p y →
      Q4.Imaginary v → Q4.sqNorm v<1 →
      p=rightAct x v+Real.sqrt (1-Q4.sqNorm v) • e →
      γ 0=x → deriv γ 0=y →
      ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0),
        let P := roundUnitMomentum F (γ t) (deriv γ t)
        ((∀ ξ, Q4.Imaginary ξ → dot P (qIsotropyField (fromReal e) ξ (γ t))=0) ∧
          ∃ c, ∀ ξ η, Q4.Imaginary ξ → Q4.Imaginary η →
            fibreHessian F.F (γ t) (deriv γ t)
              (qIsotropyField (fromReal e) ξ (γ t))
              (qIsotropyField (fromReal e) η (γ t))=c*Q4.ip ξ η)

theorem qIsotropyFieldTangent {k : ℕ} (e : QVec k) (ξ : Q4)
    (hξ : Q4.Imaginary ξ) (z : Vec (QIndex k)) :
    Tangent z (qIsotropyField e ξ z) := by
  change dot z (qIsotropyField e ξ z)=0
  rw [←qHermRealPart,qIsotropyMoment]
  have h := Q4.conjugateImaginary (qHerm e (fromReal z)) ξ hξ
  exact h

/-- The true original scalar D conclusion from the remaining
specific ODE/parallel-transport geometry. No artificial metric or
curvature conclusion is used. -/
theorem mixedDScalarFromActualTransport
    (hexist : ActualUnitGeodesicExistenceGoal)
    (htransport : ActualIsotropyJacobiTransportGoal) :
    MixedDScalarGoal := by
  intro k hk F hF hK v hv
  let x := baseX (by omega : 1≤k)
  let e := baseE hk
  let V := imag3 v
  let p := mixedRepresentative hk V
  have hx : OnSphere x := quaternionicBaseXUnit _
  have hpp : dot p p=1 := mixedRepresentativeUnit hk V (by rw [imag3Norm]; exact hv.le)
  have hpn : p≠0 := by intro h; rw [h] at hpp; simp [dot] at hpp
  have hV : Q4.Imaginary V := imag3Imaginary v
  have hVnorm : Q4.sqNorm V<1 := by rwa [imag3Norm]
  have hxp : qHerm (fromReal x) (fromReal p)=V := mixedRepresentativeMoment hk V
  have hp : Tangent x p := by
    change dot x p=0
    rw [←qHermRealPart,hxp]
    exact hV
  have he : qHerm (fromReal e) (fromReal e)=Q4.one := qHermUnitFromSphere _ (qBasisEUnit hk)
  have hxe : qHerm (fromReal x) (fromReal e)=Q4.zero := qBasisOrthogonal hk
  have hex : qHerm (fromReal e) (fromReal x)=Q4.zero := by
    rw [←qHermConj,hxe,Q4.conjZero]
  have hpv : momentCoordinates x p=v := by
    unfold momentCoordinates
    rw [hxp]
    funext i
    fin_cases i <;> simp [imagCoordinates,V,imag3]
  obtain ⟨y,hyT,hy1,hmax⟩ := actualSupportMax F x p hx hp hpn
  have hydiff := (actualAmbientSupportSmooth F x p hx hp hpn).differentiableAt (by simp)
  have hy : DualVelocity F x p y := ⟨hyT,hy1,fun u hu =>
    (supportDifferentialAtActualMax F x p y hx hp hpn hyT hy1.le hmax hydiff u).trans (dotSwapActual u y)⟩
  obtain ⟨γ,hγ,hγ0,hγd⟩ := hexist k hk F hK x y hx hyT hy1
  let P := fun t => roundUnitMomentum F (γ t) (deriv γ t)
  let Vt := fun t => momentCoordinates (γ t) (P t)
  have hstate := actualMixedStateSmallTime F (4*k-1) γ hγ x p y hx hp hpp hy hγ0 hγd (by rwa [hpv])
  have hv0 : Vt 0=v := hstate.2.1.trans hpv
  have hvc : Continuous Vt := hstate.1
  let c := phiC hk F v
  let b := Real.sqrt (1-Q4.sqNorm V)
  have hc : 0<c := actualMixedCPositive hk F hF v hv
  have hb : 0<b := Real.sqrt_pos.mpr (sub_pos.mpr hVnorm)
  have hdecomp : p=rightAct x V+b • e := rfl
  have hhy := actualMixedHorizontalVelocity hk F hF x p e y V hx hp hpp he hxe hy
    (by rwa [hpv]) hdecomp
  rw [hpv] at hhy
  have hsmall := actualHorizontalMomentNonzeroSmallTime F (4*k-1) γ hγ e x y (c*b)
    (mul_pos hc hb) hγ0 hγd hex hhy
  have hGram := htransport k hk F hF hK γ x p e y V hγ hx hp hpp hxe he hy hV hVnorm
    hdecomp hγ0 hγd
  let l := nhdsWithin (0:ℝ) (Set.Ioi 0)
  have hins : ∀ᶠ t in l, dot (Vt t) (Vt t)<1 :=
    nhdsWithin_le_nhds hstate.2.2
  have hscalar : ∀ᶠ t in l, ∃ d : ℝ, mixedD hk F (Vt t)=d • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    filter_upwards [hsmall,hGram,hins] with t hbt ht hi
    have hunit := hγ.2.1 t
    obtain ⟨hPt,hPp,hvel⟩ := actualRoundUnitMomentumDualVelocity F (γ t) (deriv γ t)
      hunit.1 hunit.2.1 hunit.2.2
    obtain ⟨hnormal,g,hg⟩ := ht
    let bt := qHerm (fromReal e) (fromReal (γ t))
    let Dt := mixedD hk F (Vt t)
    let H := support F.F (γ t) (P t)
    let ct := phiC hk F (Vt t)
    apply mixedDScalarFromFullGram Dt bt ct g H hbt
    intro u w
    have h1 := actualMixedKillingGram hk F hF (fromReal e) he (γ t) (P t) (deriv γ t)
      hunit.1 hPt hPp hvel (imag3 u) (imag3 w)
      (qIsotropyFieldTangent _ _ (imag3Imaginary u) _)
      (qIsotropyFieldTangent _ _ (imag3Imaginary w) _)
      (hnormal _ (imag3Imaginary u)) (hnormal _ (imag3Imaginary w)) hi
    rw [hg (imag3 u) (imag3 w) (imag3Imaginary u) (imag3Imaginary w)] at h1
    have hip : Q4.ip (imag3 u) (imag3 w)=dot u w := by
      simp [Q4.ip,imag3,dot,Fin.sum_univ_succ,add_assoc]
    rw [hip] at h1
    change H*(g*dot u w)=ct⁻¹*Q4.sqNorm bt*dot u w+
      dot (matrixAct Dt (mixedConjugation bt u)) (mixedConjugation bt w) at h1
    linear_combination h1
  have hlimV : Tendsto Vt l (nhds v) := by
    rw [←hv0]
    exact hvc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlimD := (actualMixedDContinuous hk F hF v hv).tendsto.comp hlimV
  haveI : NeBot l := by dsimp [l]; exact nhdsWithin_Ioi_neBot le_rfl
  exact scalarMatrixLimit (by decide : 0<3) _ _ hlimD hscalar

end
end HomogeneousRanders
