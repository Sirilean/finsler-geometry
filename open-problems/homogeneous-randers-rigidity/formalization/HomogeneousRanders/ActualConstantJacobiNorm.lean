import HomogeneousRanders.ActualConstantJacobiMetricRates

/-! The global normal Jacobi norm at constant flag curvature one,
without choosing a global parallel frame. The scalar third-order
norm equation is intrinsic across all charts. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology

theorem actualChartJacobiNormAgreement {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (γ J : ℝ → Vec ι) (hγ : UnitGeodesic n F γ)
    (hJ : NormalJacobi n F γ J) (t : ℝ) (ht : γ t∈C.X '' C.U) :
    let q := fun r => C.Y (γ r)
    let j := fun r => fderiv ℝ C.Y (γ r) (J r)
    bilinear (gMatrix (chartEnergy F C) (q t) (deriv q t)) (j t) (j t)=
      fibreHessian F.F (γ t) (deriv γ t) (J t) (J t) := by
  let q := fun r => C.Y (γ r)
  let j := fun r => fderiv ℝ C.Y (γ r) (J r)
  obtain ⟨hqt,_,hvel,hvt⟩ := geodesicChartVelocity F C γ hγ t ht
  have h := actualChartBilinearHessian F C (q t) (deriv q t) (j t) (j t) hqt hvt
  dsimp only [q,j] at h
  rw [C.rightInverse _ ht,hvel,chartJacobiLiftActual F C γ J hJ t ht] at h
  exact h

theorem actualConstantJacobiNormDerivatives {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (γ J : ℝ → Vec ι)
    (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J)
    (hK : ConstantFlag n F 1) :
    let M := fun r => fibreHessian F.F (γ r) (deriv γ r) (J r) (J r)
    ∀ t, HasDerivAt M (deriv M t) t ∧
      HasDerivAt (deriv M) (deriv (deriv M) t) t ∧
      HasDerivAt (deriv (deriv M)) (-4*deriv M t) t := by
  let M := fun r => fibreHessian F.F (γ r) (deriv γ r) (J r) (J r)
  dsimp only
  intro t
  obtain ⟨C,q₀,hq₀,hX⟩ := hK.1 (γ t) (hγ.2.1 t).1
  have ht : γ t∈C.X '' C.U := ⟨q₀,hq₀,hX⟩
  let q := fun r => C.Y (γ r)
  let v := deriv q
  let j := fun r => fderiv ℝ C.Y (γ r) (J r)
  let L := chartEnergy F C
  let G := fun r => gMatrix L (q r) (v r)
  let N := fun r => sprayVerticalMatrix L (q r) (v r)
  let D := covariantFieldValue N j
  let A := fun r => bilinear (G r) (j r) (j r)
  let B := fun r => bilinear (G r) (D r) (j r)
  let E := fun r => bilinear (G r) (D r) (D r)
  obtain ⟨W,hW,himage⟩ := C.relativelyOpen
  have htw : γ t∈W := by rw [himage] at ht; exact ht.1
  have hnear : ∀ᶠ r in nhds t, γ r∈C.X '' C.U := by
    filter_upwards [hγ.1.continuous.continuousAt.eventually (hW.mem_nhds htw)] with r hr
    rw [himage]
    exact ⟨hr,(hγ.2.1 r).1⟩
  have hMA : M =ᶠ[nhds t] A := by
    filter_upwards [hnear] with r hr
    exact (actualChartJacobiNormAgreement F C γ J hγ hJ r hr).symm
  have h1 : deriv M =ᶠ[nhds t] (fun r => 2*B r) := by
    filter_upwards [hnear,hMA.eventuallyEq_nhds] with r hr he
    exact he.deriv_eq.trans (actualConstantJacobiMetricRates F C γ J hγ hJ hK r hr).1.deriv
  have h2 : deriv (deriv M) =ᶠ[nhds t] (fun r => 2*(E r-A r)) := by
    filter_upwards [hnear,h1.eventuallyEq_nhds] with r hr he
    exact he.deriv_eq.trans (((actualConstantJacobiMetricRates F C γ J hγ hJ hK r hr).2.1).const_mul 2).deriv
  obtain ⟨hAd,hBd,hEd⟩ := actualConstantJacobiMetricRates F C γ J hγ hJ hK t ht
  have hMd := hAd.congr_of_eventuallyEq hMA
  have hMdd := (hBd.const_mul 2).congr_of_eventuallyEq h1
  have hMddd := ((hEd.sub hAd).const_mul 2).congr_of_eventuallyEq h2
  have heq : 2*(-2*B t-2*B t)= -4*deriv M t := by rw [h1.eq_of_nhds]; ring
  exact ⟨hMd.differentiableAt.hasDerivAt, hMdd.differentiableAt.hasDerivAt, by rwa [heq] at hMddd⟩

theorem actualConstantJacobiNormInitial {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (γ J : ℝ → Vec ι)
    (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J)
    (hK : ConstantFlag n F 1) (hJ0 : J 0=0) :
    let M := fun r => fibreHessian F.F (γ r) (deriv γ r) (J r) (J r)
    M 0=0 ∧ deriv M 0=0 ∧
      deriv (deriv M) 0=2*fibreHessian F.F (γ 0) (deriv γ 0) (deriv J 0) (deriv J 0) := by
  let M := fun r => fibreHessian F.F (γ r) (deriv γ r) (J r) (J r)
  obtain ⟨C,q₀,hq₀,hX⟩ := hK.1 (γ 0) (hγ.2.1 0).1
  have ht : γ 0∈C.X '' C.U := ⟨q₀,hq₀,hX⟩
  let q := fun r => C.Y (γ r)
  let v := deriv q
  let j := fun r => fderiv ℝ C.Y (γ r) (J r)
  let L := chartEnergy F C
  let G := fun r => gMatrix L (q r) (v r)
  let N := fun r => sprayVerticalMatrix L (q r) (v r)
  let D := covariantFieldValue N j
  let A := fun r => bilinear (G r) (j r) (j r)
  let B := fun r => bilinear (G r) (D r) (j r)
  let E := fun r => bilinear (G r) (D r) (D r)
  obtain ⟨W,hW,himage⟩ := C.relativelyOpen
  have htw : γ 0∈W := by rw [himage] at ht; exact ht.1
  have hnear : ∀ᶠ r in nhds 0, γ r∈C.X '' C.U := by
    filter_upwards [hγ.1.continuous.continuousAt.eventually (hW.mem_nhds htw)] with r hr
    rw [himage]
    exact ⟨hr,(hγ.2.1 r).1⟩
  have hMA : M =ᶠ[nhds 0] A := by
    filter_upwards [hnear] with r hr
    exact (actualChartJacobiNormAgreement F C γ J hγ hJ r hr).symm
  have h1 : deriv M =ᶠ[nhds 0] (fun r => 2*B r) := by
    filter_upwards [hnear,hMA.eventuallyEq_nhds] with r hr he
    exact he.deriv_eq.trans (actualConstantJacobiMetricRates F C γ J hγ hJ hK r hr).1.deriv
  have h2 : deriv (deriv M) 0=2*(E 0-A 0) := by
    rw [h1.deriv_eq]
    exact (((actualConstantJacobiMetricRates F C γ J hγ hJ hK 0 ht).2.1).const_mul 2).deriv
  have hj0 : j 0=0 := by simp [j,hJ0]
  have hD0 : D 0=deriv j 0 := by simp [D,covariantFieldValue,hj0,matrixActZeroVector]
  have hA0 : A 0=0 := by simp [A,hj0,bilinear]
  have hB0 : B 0=0 := by simp [B,hj0,bilinear]
  have hE0 : E 0=fibreHessian F.F (γ 0) (deriv γ 0) (deriv J 0) (deriv J 0) := by
    obtain ⟨hq,_,hv,hvn⟩ := geodesicChartVelocity F C γ hγ 0 ht
    unfold E
    rw [hD0,actualChartBilinearHessian F C (q 0) (v 0) _ _ hq hvn,
      C.rightInverse _ ht,hv,chartJacobiInitialDerivativeLift F C γ J hγ hJ hJ0 ht]
  exact ⟨hMA.eq_of_nhds.trans hA0,by rw [h1.eq_of_nhds,hB0,mul_zero],
    by rw [h2,hE0,hA0,sub_zero]⟩

theorem actualConstantJacobiNormSinSquare {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (γ J : ℝ → Vec ι)
    (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J)
    (hK : ConstantFlag n F 1) (hJ0 : J 0=0) :
    ∀ t, fibreHessian F.F (γ t) (deriv γ t) (J t) (J t)=
      (Real.sin t)^2*fibreHessian F.F (γ 0) (deriv γ 0) (deriv J 0) (deriv J 0) := by
  let M := fun r => fibreHessian F.F (γ r) (deriv γ r) (J r) (J r)
  let B := fibreHessian F.F (γ 0) (deriv γ 0) (deriv J 0) (deriv J 0)
  obtain ⟨h0,h1,h2⟩ := actualConstantJacobiNormInitial F γ J hγ hJ hK hJ0
  change M 0=0 at h0
  change deriv M 0=0 at h1
  have hrates := actualConstantJacobiNormDerivatives F γ J hγ hJ hK
  let E := fun r => deriv (deriv M) r+4*M r
  have hEd : ∀ r, HasDerivAt E 0 r := by
    intro r
    obtain ⟨ha,hb,hc⟩ := hrates r
    have h := hc.add (ha.const_mul 4)
    convert h using 1; ring
  have hE0 : E 0=2*B := by unfold E B; rw [h2,h0]; ring
  have hE : ∀ r, deriv (deriv M) r+4*M r=2*B :=
    fun r => (zeroDerivativeGlobal E hEd r 0).trans hE0
  let X := fun r => M r-B/2
  let P := fun r => deriv M r/2
  have hX : ∀ r, HasDerivAt X (2*P r) r := by
    intro r
    have h := (hrates r).1.sub_const (B/2)
    convert h using 1; unfold P; ring
  have hP : ∀ r, HasDerivAt P (-2*X r) r := by
    intro r
    have h := (hrates r).2.1.div_const 2
    convert h using 1
    unfold X
    linarith [hE r]
  intro t
  have h := scalarRotationSolution X P 2 hX hP t
  change M t-B/2=(M 0-B/2)*Real.cos (2*t)+(deriv M 0/2)*Real.sin (2*t) at h
  rw [h0,h1,Real.cos_two_mul] at h
  have hs := Real.sin_sq_add_cos_sq t
  change M t=(Real.sin t)^2*B
  nlinarith [congrArg (fun z => B*z) hs]

end
end HomogeneousRanders
