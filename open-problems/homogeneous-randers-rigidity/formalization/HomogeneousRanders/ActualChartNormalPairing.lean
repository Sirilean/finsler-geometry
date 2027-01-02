import HomogeneousRanders.LocalGramScalarFactor

/-! Exact transport of the ambient normality condition to the
canonical coordinate metric. No extra normality premise. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped BigOperators

theorem chartDifferentialLeftInverse {ι : Type*} [Fintype ι] {n : ℕ}
    (C : SphereChart ι n) (q u : Vec (Fin n)) (hq : q∈C.U) :
    fderiv ℝ C.Y (C.X q) (fderiv ℝ C.X q u)=u := by
  have hx := (C.smoothX.contDiffAt (C.openU.mem_nhds hq)).differentiableAt (by simp)
  have hy := (C.smoothY.contDiffAt (C.YdomainOpen.mem_nhds
    (C.imageInYdomain ⟨q,hq,rfl⟩))).differentiableAt (by simp)
  have h := hy.hasFDerivAt.comp q hx.hasFDerivAt
  have he : (fun p => C.Y (C.X p)) =ᶠ[nhds q] id := by
    filter_upwards [C.openU.mem_nhds hq] with p hp
    exact C.leftInverse p hp
  have hd := (h.congr_of_eventuallyEq he.symm).fderiv
  rw [fderiv_id] at hd
  have hdu := congrArg (fun T : Vec (Fin n) →L[ℝ] Vec (Fin n) => T u) hd
  exact hdu.symm

theorem chartDifferentialInverseOnTangent {ι : Type*} [Fintype ι] {n : ℕ}
    (C : SphereChart ι n) (q : Vec (Fin n)) (w : Vec ι)
    (hq : q∈C.U) (hw : Tangent (C.X q) w) :
    fderiv ℝ C.X q (fderiv ℝ C.Y (C.X q) w)=w := by
  obtain ⟨u,hu,_⟩ := C.tangentBijective q hq w hw
  rw [←hu,chartDifferentialLeftInverse C q u hq]

theorem actualChartBilinearHessian {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v u w : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) :
    bilinear (gMatrix (chartEnergy F C) q v) w u=
      fibreHessian F.F (C.X q) (fderiv ℝ C.X q v)
        (fderiv ℝ C.X q u) (fderiv ℝ C.X q w) := by
  let L := chartEnergy F C
  let H := fderiv ℝ (fderiv ℝ (L q)) v
  have hs := (chartEnergySmoothAtVelocity F C q v hq hv).fderiv_right (m := (⊤ : ℕ∞)) (by simp) |>.differentiableAt (by simp)
  have he : ∀ i j, gMatrix L q v i j=H (localBasis j) (localBasis i) := by
    intro i j
    unfold gMatrix dY
    let e := localBasis i
    have hd := hs.hasFDerivAt
    have hall := hd.clm_apply (hasFDerivAt_const e v)
    have hder := hall.fderiv
    change fderiv ℝ (fun z => fderiv ℝ (L q) z e) v (localBasis j)=_
    rw [hder]
    simp [H,L,e]
  rw [←chartEnergySecondDerivative F C q v u w hq hv]
  change bilinear (gMatrix L q v) w u=H u w
  rw [hessianBilinearExpansion]
  unfold bilinear
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [he]
  ring

theorem actualChartJacobiNormal {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (γ J : ℝ → Vec ι) (hγ : UnitGeodesic n F γ)
    (hJ : NormalJacobi n F γ J) (t : ℝ) (ht : γ t∈C.X '' C.U) :
    let q := fun r => C.Y (γ r)
    let j := fun r => fderiv ℝ C.Y (γ r) (J r)
    bilinear (gMatrix (chartEnergy F C) (q t) (deriv q t)) (deriv q t) (j t)=0 := by
  let q := fun r => C.Y (γ r)
  let j := fun r => fderiv ℝ C.Y (γ r) (J r)
  obtain ⟨hq,_,hvel,hv⟩ := geodesicChartVelocity F C γ hγ t ht
  have hbase : C.X (q t)=γ t := C.rightInverse (γ t) ht
  have htan : Tangent (C.X (q t)) (J t) := by rw [hbase]; exact (hJ.2.1 t).1
  have hlift : fderiv ℝ C.X (q t) (j t)=J t := by
    change fderiv ℝ C.X (q t) (fderiv ℝ C.Y (γ t) (J t))=J t
    rw [←hbase]
    exact chartDifferentialInverseOnTangent C (q t) (J t) hq htan
  change bilinear (gMatrix (chartEnergy F C) (q t) (deriv q t)) (deriv q t) (j t)=0
  rw [bilinearSymmetric _ (actualChartMetricSymmetric F C (q t) (deriv q t) hq hv)]
  rw [actualChartBilinearHessian F C (q t) (deriv q t) (deriv q t) (j t) hq hv,
    hbase,hvel,hlift]
  exact (hJ.2.1 t).2

end
end HomogeneousRanders
