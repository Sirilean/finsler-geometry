import HomogeneousRanders.ActualJacobiScaling

/-! Pass the common coordinate Gram to the genuine ambient
Finsler Hessian. At a zero Jacobi field the derivative of the
chart differential times that field vanishes, giving the exact
initial ambient derivative without a chosen connection. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

theorem chartJacobiLiftActual {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (γ J : ℝ → Vec ι) (hJ : NormalJacobi n F γ J)
    (t : ℝ) (ht : γ t∈C.X '' C.U) :
    let q := fun r => C.Y (γ r)
    let j := fun r => fderiv ℝ C.Y (γ r) (J r)
    fderiv ℝ C.X (q t) (j t)=J t := by
  let q := fun r => C.Y (γ r)
  have hq : q t∈C.U := chartInverseInDomain C (γ t) ht
  have hbase : C.X (q t)=γ t := C.rightInverse (γ t) ht
  have htan : Tangent (C.X (q t)) (J t) := by rw [hbase]; exact (hJ.2.1 t).1
  change fderiv ℝ C.X (q t) (fderiv ℝ C.Y (γ t) (J t))=J t
  rw [←hbase]
  exact chartDifferentialInverseOnTangent C (q t) (J t) hq htan

theorem chartJacobiInitialDerivativeLift {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (γ J : ℝ → Vec ι) (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J)
    (hJ0 : J 0=0) (ht : γ 0∈C.X '' C.U) :
    let q := fun r => C.Y (γ r)
    let j := fun r => fderiv ℝ C.Y (γ r) (J r)
    fderiv ℝ C.X (q 0) (deriv j 0)=deriv J 0 := by
  let q := fun r => C.Y (γ r)
  let j := fun r => fderiv ℝ C.Y (γ r) (J r)
  let A := fun r => fderiv ℝ C.X (q r)
  obtain ⟨hq0,hqs,_,_⟩ := geodesicChartVelocity F C γ hγ 0 ht
  have hA : ContDiffAt ℝ ∞ A 0 :=
    ((C.smoothX.contDiffAt (C.openU.mem_nhds hq0)).fderiv_right (by simp)).comp 0 hqs
  have hj : ContDiffAt ℝ ∞ j 0 := actualChartJacobiSmooth F C γ J hγ hJ 0 ht
  have hd := ((hA.differentiableAt (by simp)).hasDerivAt.clm_apply
    ((hj.differentiableAt (by simp)).hasDerivAt))
  have hj0 : j 0=0 := by simp [j,hJ0]
  obtain ⟨W,hW,himage⟩ := C.relativelyOpen
  have h0W : γ 0∈W := by rw [himage] at ht; exact ht.1
  have hnear : ∀ᶠ t in nhds 0, γ t∈C.X '' C.U := by
    filter_upwards [hγ.1.continuous.continuousAt.eventually (hW.mem_nhds h0W)] with t htw
    rw [himage]
    exact ⟨htw,(hγ.2.1 t).1⟩
  have he : (fun t => A t (j t))=ᶠ[nhds 0] J := by
    filter_upwards [hnear] with t ht
    exact chartJacobiLiftActual F C γ J hJ t ht
  have hder := (hd.congr_of_eventuallyEq he.symm).deriv
  simpa [hj0,A] using hder.symm

theorem actualLocalAllAmbientJacobiGram {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (hn : 2≤n)
    (γ : ℝ → Vec ι) (hγ : UnitGeodesic n F γ)
    (hflag : ScalarFlag n F) (ht : γ 0∈C.X '' C.U) :
    ∃ s : ℝ → ℝ, ∃ δ>0,
      (∀ t∈Set.Ioo 0 δ, 0<s t) ∧
      ∀ J K : ℝ → Vec ι, NormalJacobi n F γ J → NormalJacobi n F γ K →
      J 0=0 → K 0=0 →
      ∀ t∈Set.Ioo 0 δ,
        fibreHessian F.F (γ t) (deriv γ t) (J t) (K t)=
        s t^2*fibreHessian F.F (γ 0) (deriv γ 0) (deriv J 0) (deriv K 0) := by
  let q := fun r => C.Y (γ r)
  let v := deriv q
  let L := chartEnergy F C
  let G := fun r => gMatrix L (q r) (v r)
  obtain ⟨s,δ,hδ,hs,hgram⟩ := actualLocalAllChartJacobiGram F C hn γ hγ hflag ht
  refine ⟨s,δ,hδ,hs,?_⟩
  intro J K hJ hK hJ0 hK0 t htt
  let j := fun r => fderiv ℝ C.Y (γ r) (J r)
  let k := fun r => fderiv ℝ C.Y (γ r) (K r)
  obtain ⟨hct,hg⟩ := hgram J K hJ hK hJ0 hK0 t htt
  obtain ⟨hq,_,hv,hvn⟩ := geodesicChartVelocity F C γ hγ t hct
  obtain ⟨hq0,_,hv0,hv0n⟩ := geodesicChartVelocity F C γ hγ 0 ht
  have hbase : C.X (q t)=γ t := C.rightInverse _ hct
  have hbase0 : C.X (q 0)=γ 0 := C.rightInverse _ ht
  have hnow : bilinear (G t) (j t) (k t)=fibreHessian F.F (γ t) (deriv γ t) (J t) (K t) := by
    rw [bilinearSymmetric _ (actualChartMetricSymmetric F C (q t) (v t) hq hvn)]
    rw [actualChartBilinearHessian F C (q t) (v t) (j t) (k t) hq hvn,
      hbase,hv,chartJacobiLiftActual F C γ J hJ t hct,
      chartJacobiLiftActual F C γ K hK t hct]
  have hinitial : bilinear (G 0) (deriv j 0) (deriv k 0)=
      fibreHessian F.F (γ 0) (deriv γ 0) (deriv J 0) (deriv K 0) := by
    rw [bilinearSymmetric _ (actualChartMetricSymmetric F C (q 0) (v 0) hq0 hv0n)]
    rw [actualChartBilinearHessian F C (q 0) (v 0) (deriv j 0) (deriv k 0) hq0 hv0n,
      hbase0,hv0,chartJacobiInitialDerivativeLift F C γ J hγ hJ hJ0 ht,
      chartJacobiInitialDerivativeLift F C γ K hγ hK hK0 ht]
  rwa [hnow,hinitial] at hg

end
end HomogeneousRanders
