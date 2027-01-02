import HomogeneousRanders.ActualParallelMetricTransport

/-! Genuine parallel fields preserve the actual Finsler fundamental
tensor along the original geodesic. Work in a real chart near
each interior time, differentiate the actual tangent lift of the
ambient linear ODE solution, and apply exact canonical metric
compatibility. No curvature assumption is introduced. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff

theorem actualAmbientParallelChartEquation {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (γ : ℝ→Vec (Fin (n+1)))
    (hγ : UnitGeodesic n F γ) (hAtlas : HasAtlas (ι:=Fin (n+1)) n)
    (T : ℝ) (W : ℝ→Vec (Fin (n+1)))
    (hWd : ∀ t∈Icc 0 T,HasDerivAt W (actualParallelCoefficientAlong F γ hγ hAtlas t (W t)) t)
    (hWt : ∀ t∈Icc 0 T,Tangent (γ t) (W t))
    (C : SphereChart (Fin (n+1)) n) (t : ℝ) (ht : t∈Ioo 0 T) (hC : γ t∈C.X '' C.U) :
    let q := fun r=>C.Y (γ r)
    let j := fun r=>fderiv ℝ C.Y (γ r) (W r)
    HasDerivAt j (-matrixAct (sprayVerticalMatrix (chartEnergy F C) (q t) (deriv q t)) (j t)) t := by
  let q := fun r=>C.Y (γ r)
  let j := fun r=>fderiv ℝ C.Y (γ r) (W r)
  let v := deriv q
  let N := sprayVerticalMatrix (chartEnergy F C) (q t) (v t)
  have htI : t∈Icc 0 T := ⟨ht.1.le,ht.2.le⟩
  obtain ⟨hq,hqs,hv,hvn⟩ := geodesicChartVelocity F C γ hγ t hC
  have hX : C.X (q t)=γ t := C.rightInverse _ hC
  have hj : fderiv ℝ C.X (q t) (j t)=W t := by
    change fderiv ℝ C.X (q t) (fderiv ℝ C.Y (γ t) (W t))=W t
    rw [←hX]
    exact chartDifferentialInverseOnTangent C _ _ hq (hX ▸ hWt t htI)
  have hunit : F.F (C.X (q t)) (fderiv ℝ C.X (q t) (v t))=1 := by rw [hX,hv];exact (hγ.2.1 t).2.2
  have hf := actualParallelCoefficientChartFormula F C (q t) (v t) (j t) hq hvn hunit
  rw [hX,hv,hj] at hf
  have hW := hWd t htI
  rw [actualParallelCoefficientRegistration F γ hγ hAtlas C t (W t) hC,hf] at hW
  have hY := C.smoothY.contDiffAt (C.YdomainOpen.mem_nhds (C.imageInYdomain hC))
  have hD := (hY.fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    (hγ.1.differentiable (by simp) t).hasDerivAt
  have hJ := hD.clm_apply (hWd t htI)
  have hJ' : HasDerivAt j (deriv j t) t := hJ.differentiableAt.hasDerivAt
  have hCX := C.smoothX.contDiffAt (C.openU.mem_nhds hq)
  have hDX := (hCX.fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    (hqs.differentiableAt (by simp)).hasDerivAt
  have hLift := hDX.clm_apply hJ'
  obtain ⟨U,hU,hCU⟩ := C.relativelyOpen
  have hUt : γ t∈U := by rw [hCU] at hC;exact hC.1
  have he : (fun r=>fderiv ℝ C.X (q r) (j r))=ᶠ[nhds t] W := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2,
      hγ.1.continuous.continuousAt.eventually (hU.mem_nhds hUt)] with r hr hrU
    have hCr : γ r∈C.X '' C.U := by rw [hCU];exact ⟨hrU,(hγ.2.1 r).1⟩
    have hx := C.rightInverse _ hCr
    change fderiv ℝ C.X (q r) (fderiv ℝ C.Y (γ r) (W r))=W r
    rw [←hx]
    exact chartDifferentialInverseOnTangent C _ _
      (chartInverseInDomain C _ hCr) (hx ▸ hWt r ⟨hr.1.le,hr.2.le⟩)
  have hh := (hLift.congr_of_eventuallyEq he.symm).unique hW
  change ((fderiv ℝ (fderiv ℝ C.X) (q t)) (v t)) (j t)+
    fderiv ℝ C.X (q t) (deriv j t)=
    ((fderiv ℝ (fderiv ℝ C.X) (q t)) (v t)) (j t)-
    fderiv ℝ C.X (q t) (matrixAct N (j t)) at hh
  have hEq : fderiv ℝ C.X (q t) (deriv j t)=fderiv ℝ C.X (q t) (-matrixAct N (j t)) := by
    rw [map_neg]
    rw [sub_eq_add_neg] at hh
    exact add_left_cancel hh
  rw [chartTangentInjective C (q t) hq hEq] at hJ'
  exact hJ'

theorem actualJointFibreHessianSmooth {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x y : Vec ι)
    (hx : OnSphere x) (hy : Tangent x y) (hyn : y≠0) :
    ContDiffAt ℝ ∞ (fun z : Vec ι×Vec ι=>fderiv ℝ (fun w=>fderiv ℝ (energy F.F z.1) w) z.2) (x,y) := by
  let f := fun (z : Vec ι×Vec ι) (w : Vec ι)=>fderiv ℝ (energy F.F z.1) w
  let g := fun z : Vec ι×Vec ι=>z.2
  have hs := jointFibreDerivativeSmooth F x y hx hy hyn
  have hmap : ContDiffAt ℝ ∞ (fun z : (Vec ι×Vec ι)×Vec ι=>(z.1.1,z.2)) ((x,y),y) := by fun_prop
  have hf : ContDiffAt ℝ ∞ (Function.uncurry f) ((x,y),g (x,y)) := by
    have h := hs.comp ((x,y),y) (f := fun z : (Vec ι×Vec ι)×Vec ι=>(z.1.1,z.2)) hmap
    exact h
  exact hf.fderiv (by fun_prop : ContDiffAt ℝ ∞ g (x,y)) (by simp)

theorem actualParallelAmbientGramConstant {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (γ : ℝ→Vec (Fin (n+1)))
    (hγ : UnitGeodesic n F γ) (hAtlas : HasAtlas (ι:=Fin (n+1)) n)
    (T : ℝ) (hT : 0≤T) (W Z : ℝ→Vec (Fin (n+1)))
    (hWd : ∀ t∈Icc 0 T,HasDerivAt W (actualParallelCoefficientAlong F γ hγ hAtlas t (W t)) t)
    (hZd : ∀ t∈Icc 0 T,HasDerivAt Z (actualParallelCoefficientAlong F γ hγ hAtlas t (Z t)) t)
    (hWt : ∀ t∈Icc 0 T,Tangent (γ t) (W t))
    (hZt : ∀ t∈Icc 0 T,Tangent (γ t) (Z t)) :
    ∀ t∈Icc 0 T,fibreHessian F.F (γ t) (deriv γ t) (W t) (Z t)=
      fibreHessian F.F (γ 0) (deriv γ 0) (W 0) (Z 0) := by
  let g := fun t=>fibreHessian F.F (γ t) (deriv γ t) (W t) (Z t)
  have hg : ∀ t∈Icc 0 T,ContinuousAt g t := by
    intro t ht
    have hz := hγ.2.1 t
    have hyn : deriv γ t≠0 := by intro h;have h1:=hz.2.2;rw [h,F.zero _ hz.1] at h1;norm_num at h1
    have hS := actualJointFibreHessianSmooth F (γ t) (deriv γ t) hz.1 hz.2.1 hyn
    have hγs : ContDiffAt ℝ ∞ γ t := hγ.1.contDiffAt
    have hvs : ContDiffAt ℝ ∞ (deriv γ) t := (hγs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
    exact (((hS.comp t (hγs.prodMk hvs)).continuousAt.clm_apply (hWd t ht).continuousAt).clm_apply (hZd t ht).continuousAt)
  have hg0 : ∀ t∈Ioo 0 T,HasDerivAt g 0 t := by
    intro t ht
    let C := actualCurveChosenChart hAtlas γ (fun r=>(hγ.2.1 r).1) t
    have hC := actualCurveChosenChartMember hAtlas γ (fun r=>(hγ.2.1 r).1) t
    let q := fun r=>C.Y (γ r)
    let v := deriv q
    let j := fun r=>fderiv ℝ C.Y (γ r) (W r)
    let k := fun r=>fderiv ℝ C.Y (γ r) (Z r)
    let G := fun r=>gMatrix (chartEnergy F C) (q r) (v r)
    let N := sprayVerticalMatrix (chartEnergy F C) (q t) (v t)
    have hJ := actualAmbientParallelChartEquation F γ hγ hAtlas T W hWd hWt C t ht hC
    have hK := actualAmbientParallelChartEquation F γ hγ hAtlas T Z hZd hZt C t ht hC
    obtain ⟨hqt,hqs,_,hvt⟩ := geodesicChartVelocity F C γ hγ t hC
    have hq := (hqs.differentiableAt (by simp)).hasDerivAt
    have hv : HasDerivAt v ((-2:ℝ) • spray (chartEnergy F C) (q t) (v t)) t := by
      have hd : ContDiffAt ℝ ∞ v t := (hqs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
      have he : deriv v t = (-2:ℝ) • spray (chartEnergy F C) (q t) (v t) := hγ.2.2 C t hC
      rw [←he]
      exact (hd.differentiableAt (by simp)).hasDerivAt
    have hG : ∀ i j,HasDerivAt (fun r=>G r i j) ((N.transpose*G t+G t*N) i j) t := by
      intro i l
      have h := chartMetricEntryAlongGeodesic (chartEnergy F C) q v t i l hq hv
        (actualChartEnergyJointSmooth F C (q t) (v t) hqt hvt)
      rw [←actualCanonicalMetricAlongGeodesic F C q v t hqt hvt hq hv] at h
      exact h
    have hD := parallelMetricDerivativeZero G N j k t hG hJ hK
    obtain ⟨U,hU,hCU⟩ := C.relativelyOpen
    have hUt : γ t∈U := by rw [hCU] at hC;exact hC.1
    have he : (fun r=>bilinear (G r) (j r) (k r))=ᶠ[nhds t] g := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2,hγ.1.continuous.continuousAt.eventually (hU.mem_nhds hUt)] with r hr hrU
      have hCr : γ r∈C.X '' C.U := by rw [hCU];exact ⟨hrU,(hγ.2.1 r).1⟩
      obtain ⟨hqr,_,hvr,hvrn⟩ := geodesicChartVelocity F C γ hγ r hCr
      have hx := C.rightInverse _ hCr
      have hj : fderiv ℝ C.X (q r) (j r)=W r := by
        unfold j;rw [←hx]
        exact chartDifferentialInverseOnTangent C _ _ hqr (hx ▸ hWt r ⟨hr.1.le,hr.2.le⟩)
      have hk : fderiv ℝ C.X (q r) (k r)=Z r := by
        unfold k;rw [←hx]
        exact chartDifferentialInverseOnTangent C _ _ hqr (hx ▸ hZt r ⟨hr.1.le,hr.2.le⟩)
      have h := actualChartPairAmbientRegistration F C γ hγ r hCr (j r) (k r)
      dsimp only at h
      unfold q at hj hk
      rwa [hj,hk] at h
    exact hD.congr_of_eventuallyEq he.symm
  intro t ht
  rcases eq_or_lt_of_le ht.1 with ht0|htp
  · rw [←ht0]
  have hC : ContinuousOn g (Icc 0 t) := by
    intro r hr
    by_cases h0 : r=0
    · subst r; exact (hg 0 ⟨le_rfl,hT⟩).continuousWithinAt
    exact (hg r ⟨hr.1,hr.2.trans ht.2⟩).continuousWithinAt
  have hD : DifferentiableOn ℝ g (Ioo 0 t) := fun r hr=>
    (hg0 r ⟨hr.1,hr.2.trans_le ht.2⟩).differentiableAt.differentiableWithinAt
  obtain ⟨r,hr,he⟩ := exists_deriv_eq_slope g htp hC hD
  rw [(hg0 r ⟨hr.1,hr.2.trans_le ht.2⟩).deriv] at he
  have hzero := (div_eq_zero_iff.mp he.symm).resolve_right (ne_of_gt (sub_pos.mpr htp))
  linarith

end
end HomogeneousRanders
