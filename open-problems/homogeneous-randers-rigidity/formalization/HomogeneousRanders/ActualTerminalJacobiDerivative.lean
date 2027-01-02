import HomogeneousRanders.ActualGlobalScalarGeneral
/-! Terminal derivative of every zero-initial normal Jacobi field at an
actual scalar conjugate root; no choice of global parallel frame. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ContDiff
theorem chartJacobiDerivativeLiftAtZero {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (γ J : ℝ → Vec ι) (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J)
    (τ : ℝ) (hJ0 : J τ=0) (ht : γ τ∈C.X '' C.U) :
    let q := fun r => C.Y (γ r)
    let j := fun r => fderiv ℝ C.Y (γ r) (J r)
    fderiv ℝ C.X (q τ) (deriv j τ)=deriv J τ := by
  let q := fun r => C.Y (γ r)
  let j := fun r => fderiv ℝ C.Y (γ r) (J r)
  let A := fun r => fderiv ℝ C.X (q r)
  obtain ⟨hq0,hqs,_,_⟩ := geodesicChartVelocity F C γ hγ τ ht
  have hA : ContDiffAt ℝ ∞ A τ :=
    ((C.smoothX.contDiffAt (C.openU.mem_nhds hq0)).fderiv_right (by simp)).comp τ hqs
  have hj := actualChartJacobiSmooth F C γ J hγ hJ τ ht
  have hd := ((hA.differentiableAt (by simp)).hasDerivAt.clm_apply
    ((hj.differentiableAt (by simp)).hasDerivAt))
  have hj0 : j τ=0 := by simp [j,hJ0]
  obtain ⟨W,hW,himage⟩ := C.relativelyOpen
  have h0W : γ τ∈W := by rw [himage] at ht; exact ht.1
  have hnear : ∀ᶠ t in nhds τ, γ t∈C.X '' C.U := by
    filter_upwards [hγ.1.continuous.continuousAt.eventually (hW.mem_nhds h0W)] with t htw
    rw [himage]
    exact ⟨htw,(hγ.2.1 t).1⟩
  have he : (fun t => A t (j t))=ᶠ[nhds τ] J := by
    filter_upwards [hnear] with t ht
    exact chartJacobiLiftActual F C γ J hJ t ht
  have hder := (hd.congr_of_eventuallyEq he.symm).deriv
  simpa [hJ0,A] using hder.symm

theorem actualAmbientCovariantAtZeroFieldAt {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (γ J : ℝ → Vec ι) (hγ : UnitGeodesic n F γ)
    (hJ : NormalJacobi n F γ J) (hAtlas : HasAtlas (ι:=ι) n) (τ : ℝ) (hJ0 : J τ=0) :
    actualAmbientCovariant F γ J hγ hAtlas τ=deriv J τ := by
  let C := actualCurveChosenChart hAtlas γ (fun r => (hγ.2.1 r).1) τ
  have ht := actualCurveChosenChartMember hAtlas γ (fun r => (hγ.2.1 r).1) τ
  rw [actualAmbientCovariantRegistration F C γ J hγ hJ hAtlas τ ht]
  let q := fun r => C.Y (γ r)
  let j := fun r => fderiv ℝ C.Y (γ r) (J r)
  have hj0 : j τ=0 := by simp [j,hJ0]
  unfold chartAmbientCovariant coordinateCovariantAt
  change fderiv ℝ C.X (q τ) (deriv j τ+
      fderiv ℝ (spray (chartEnergy F C) (q τ)) (deriv q τ) (j τ))=deriv J τ
  rw [hj0,map_zero,add_zero]
  exact chartJacobiDerivativeLiftAtZero F C γ J hγ hJ τ hJ0 ht

theorem actualZeroInitialJacobiAtScalarRoot {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hflag : ScalarFlag n F) (hn : 2≤n)
    (γ J : ℝ→Vec ι) (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J)
    (hJ0 : J 0=0) (T : ℝ) (hT : ConjugateAt n F γ T) :
    J T=0 ∧ (deriv J T=0 → deriv J 0=0) := by
  let κ := actualGlobalScalarGeneral F hflag hn γ hγ
  obtain ⟨f,fp,g,gp,hf0,hfp0,hg0,hgp0,hf,hfp,hg,hgp,hW,hconj⟩ :=
    actualGeneralScalarFundamental F hflag hn γ hγ
  have hgT := (hconj T).mp hT
  let D := actualAmbientCovariant F γ J hγ hflag.1
  let M := actualJacobiMetricPair F γ J J
  let A := actualJacobiMetricPair F γ D J
  let B := actualJacobiMetricPair F γ J D
  let C := actualJacobiMetricPair F γ D D
  have hM0 : M 0=0 := by
    unfold M actualJacobiMetricPair fibreHessian
    rw [hJ0,map_zero]
  have hA0 : A 0=0 := by
    unfold A actualJacobiMetricPair fibreHessian
    rw [hJ0,map_zero]
  have hB0 : B 0=0 := by
    unfold B actualJacobiMetricPair fibreHessian
    rw [hJ0,map_zero,ContinuousLinearMap.zero_apply]
  have hκ := actualGlobalScalarNormalOperatorGeneral F hflag hn γ hγ
  have hG := actualGlobalJacobiGramExpansion F γ J J hγ hJ hJ hflag.1
    κ f fp g gp hκ hf0 hfp0 hg0 hgp0 hf hfp hg hgp hW T
  change M T=f T^2*M 0+f T*g T*(A 0+B 0)+g T^2*C 0 at hG
  rw [hM0,hA0,hB0,hgT] at hG
  simp at hG
  obtain ⟨hx,hy,hu⟩ := hγ.2.1 T
  have hv : deriv γ T≠0 := by intro h;rw [h,F.zero _ hx] at hu;norm_num at hu
  have hJT : J T=0 := by
    by_contra hj
    have hp := F.strongConvex _ _ _ hx hy hv (hJ.2.1 T).1 hj
    exact (ne_of_gt hp) hG
  refine ⟨hJT,?_⟩
  intro hJd
  have hDT : D T=0 := by
    change actualAmbientCovariant F γ J hγ hflag.1 T=0
    rw [actualAmbientCovariantAtZeroFieldAt F γ J hγ hJ hflag.1 T hJT,hJd]
  have hRates := actualGlobalJacobiPairRates F γ J J hγ hJ hJ hflag.1 κ hκ
  let a := fun t=> -fp t
  have ha : ∀ t,HasDerivAt a (κ t*f t) t := fun t=>by simpa [a] using (hfp t).neg
  have hb : ∀ t,HasDerivAt f (-a t) t := fun t=>by simpa [a] using hf t
  have hInv := jacobiPairInvariantCombination κ M A B C a (fun t=>κ t*f t)
    f (fun t=> -a t) a (fun t=>κ t*f t) f (fun t=> -a t)
    (fun t=>(hRates t).1) (fun t=>(hRates t).2.1)
    (fun t=>(hRates t).2.2.1) (fun t=>(hRates t).2.2.2)
    ha hb ha hb (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) T
  have hMT : M T=0 := hG
  have hAT : A T=0 := by unfold A actualJacobiMetricPair fibreHessian;rw [hJT,map_zero]
  have hBT : B T=0 := by unfold B actualJacobiMetricPair fibreHessian;rw [hDT,map_zero]
  have hCT : C T=0 := by
    unfold C actualJacobiMetricPair fibreHessian
    rw [hDT,map_zero]
  rw [hMT,hAT,hBT,hCT,hM0,hA0,hB0] at hInv
  simp [a,hf0,hfp0] at hInv
  obtain ⟨hx0,hy0,hu0⟩ := hγ.2.1 0
  have hv0 : deriv γ 0≠0 := by intro h;rw [h,F.zero _ hx0] at hu0;norm_num at hu0
  have hD0 : D 0=deriv J 0 := actualAmbientCovariantAtZeroField F γ J hγ hJ hflag.1 hJ0
  by_contra hj0
  have hp := F.strongConvex _ _ _ hx0 hy0 hv0
    (actualAmbientCovariantTangent F γ J hγ hJ hflag.1 0) (by change D 0≠0; rwa [hD0])
  exact (ne_of_gt hp) hInv.symm
end
end HomogeneousRanders
