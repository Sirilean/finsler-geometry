import HomogeneousRanders.ScalarJacobiGlobalGramExpansion
import HomogeneousRanders.ActualAmbientCovariantNormal

/-! Every actual conjugate time along the same scalar-flag
geodesic forces the genuine sine-type scalar fundamental
solution to vanish. This follows from the global Gram and
its actual zero-initial-value derivative, without assuming
an exponential-coordinate differential. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem actualAmbientCovariantAtZeroField {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (γ J : ℝ → Vec ι) (hγ : UnitGeodesic n F γ)
    (hJ : NormalJacobi n F γ J) (hAtlas : HasAtlas (ι:=ι) n) (hJ0 : J 0=0) :
    actualAmbientCovariant F γ J hγ hAtlas 0=deriv J 0 := by
  let C := actualCurveChosenChart hAtlas γ (fun r => (hγ.2.1 r).1) 0
  have ht := actualCurveChosenChartMember hAtlas γ (fun r => (hγ.2.1 r).1) 0
  rw [actualAmbientCovariantRegistration F C γ J hγ hJ hAtlas 0 ht]
  let q := fun r => C.Y (γ r)
  let j := fun r => fderiv ℝ C.Y (γ r) (J r)
  have hj0 : j 0=0 := by simp [j,hJ0]
  unfold chartAmbientCovariant coordinateCovariantAt
  change fderiv ℝ C.X (q 0) (deriv j 0+
      fderiv ℝ (spray (chartEnergy F C) (q 0)) (deriv q 0) (j 0))=deriv J 0
  rw [hj0,map_zero,add_zero]
  exact chartJacobiInitialDerivativeLift F C γ J hγ hJ hJ0 ht

theorem actualScalarConjugateImpliesSineZero {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (γ : ℝ → Vec ι) (hγ : UnitGeodesic n F γ)
    (hAtlas : HasAtlas (ι:=ι) n) (κ f fp g gp : ℝ → ℝ)
    (hκ : ∀ C : SphereChart ι n, ∀ t, γ t∈C.X '' C.U →
       let q := fun r => C.Y (γ r)
       let v := deriv q
       let L := chartEnergy F C
       ∀ u, bilinear (gMatrix L (q t) (v t)) (v t) u=0 →
       matrixAct (curvatureMatrix L (q t) (v t)) u=κ t • u)
    (hf0 : f 0=1) (hfp0 : fp 0=0) (hg0 : g 0=0) (hgp0 : gp 0=1)
    (hf : ∀ t, HasDerivAt f (fp t) t)
    (hfp : ∀ t, HasDerivAt fp (-κ t*f t) t)
    (hg : ∀ t, HasDerivAt g (gp t) t)
    (hgp : ∀ t, HasDerivAt gp (-κ t*g t) t)
    (hW : ∀ t, f t*gp t-fp t*g t=1)
    (T : ℝ) (hT : ConjugateAt n F γ T) : g T=0 := by
  obtain ⟨J,hJ,hJ0,hJT,hJd0⟩ := hT
  let D := actualAmbientCovariant F γ J hγ hAtlas
  have hd0 : D 0=deriv J 0 := actualAmbientCovariantAtZeroField F γ J hγ hJ hAtlas hJ0
  have hDpos : 0<fibreHessian F.F (γ 0) (deriv γ 0) (D 0) (D 0) := by
    obtain ⟨hx,hy,hu⟩ := hγ.2.1 0
    have hv : deriv γ 0≠0 := by intro h;rw [h,F.zero _ hx] at hu;norm_num at hu
    exact F.strongConvex _ _ _ hx hy hv (actualAmbientCovariantTangent F γ J hγ hJ hAtlas 0)
      (by rwa [hd0])
  have h := actualGlobalJacobiGramExpansion F γ J J hγ hJ hJ hAtlas κ f fp g gp hκ
    hf0 hfp0 hg0 hgp0 hf hfp hg hgp hW T
  unfold actualJacobiMetricPair at h
  have hzero1 : fibreHessian F.F (γ 0) (deriv γ 0) (J 0) (J 0)=0 := by
    rw [hJ0];unfold fibreHessian;rw [map_zero]
  have hzero2 : fibreHessian F.F (γ 0) (deriv γ 0) (D 0) (J 0)=0 := by
    rw [hJ0];unfold fibreHessian;rw [map_zero]
  have hzero3 : fibreHessian F.F (γ 0) (deriv γ 0) (J 0) (D 0)=0 := by
    rw [hJ0];unfold fibreHessian;rw [map_zero,ContinuousLinearMap.zero_apply]
  have hzero4 : fibreHessian F.F (γ T) (deriv γ T) (J T) (J T)=0 := by
    rw [hJT];unfold fibreHessian;rw [map_zero]
  change fibreHessian F.F (γ T) (deriv γ T) (J T) (J T)=
    f T^2*fibreHessian F.F (γ 0) (deriv γ 0) (J 0) (J 0)+
    f T*g T*(fibreHessian F.F (γ 0) (deriv γ 0) (D 0) (J 0)+
      fibreHessian F.F (γ 0) (deriv γ 0) (J 0) (D 0))+
    g T^2*fibreHessian F.F (γ 0) (deriv γ 0) (D 0) (D 0) at h
  rw [hzero1,hzero2,hzero3,hzero4] at h
  simp only [mul_zero,add_zero,zero_add] at h
  have hsq : g T^2=0 := (mul_eq_zero.mp h.symm).resolve_right (ne_of_gt hDpos)
  nlinarith

end
end HomogeneousRanders
