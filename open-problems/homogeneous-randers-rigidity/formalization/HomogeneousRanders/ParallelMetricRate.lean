import HomogeneousRanders.CanonicalMetricCompatibility

/-!
# Actual metric compatibility along the coordinate geodesic

The rate appearing in the connection identity is the genuine time
derivative of g. Symmetry follows by differentiating the actual
symmetric Hessian on a local slit neighborhood. Thus the canonical
connection is metric along the original geodesic.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology
open scoped BigOperators

theorem chartMetricEntryAlongGeodesic {n : ℕ}
    (L : LocalL n) (q v : ℝ → Vec (Fin n)) (t : ℝ) (i j : Fin n)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v ((-2:ℝ) • spray L (q t) (v t)) t)
    (hL : ContDiffAt ℝ ∞ (Function.uncurry L) (q t,v t)) :
    HasDerivAt (fun s => gMatrix L (q s) (v s) i j)
      (chartMetricRate L (q t) (v t) i j) t := by
  let f := fun z : Vec (Fin n) × Vec (Fin n) => gMatrix L z.1 z.2 i j
  have hg := (localGMatrixEntriesSmooth L (q t) (v t) hL i j).differentiableAt (by simp)
  have hd := hg.hasFDerivAt.comp_hasDerivAt t (hq.prodMk hv)
  rw [splitProductDerivative f (q t) (v t) _ _ hg,
    derivativeCoordinateExpansion,derivativeCoordinateExpansion] at hd
  convert hd using 1
  unfold chartMetricRate dX dY f
  simp only [Pi.smul_apply,smul_eq_mul,neg_mul]
  have h : (∑ k, -(2*spray L (q t) (v t) k)*
      fderiv ℝ (fun p => gMatrix L (q t) p i j) (v t) (localBasis k)) =
      -(∑ k, 2*fderiv ℝ (fun p => gMatrix L (q t) p i j) (v t) (localBasis k)*
        spray L (q t) (v t) k) := by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  simp only [neg_mul] at h
  rw [h,sub_eq_add_neg]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem actualChartMetricSymmetric {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (q v : Vec (Fin n)) (hq : q∈C.U) (hv : v≠0) :
    (gMatrix (chartEnergy F C) q v).transpose=gMatrix (chartEnergy F C) q v := by
  ext i j
  exact localVelocityHessianSymm (chartEnergy F C) q v j i
    (actualChartEnergyJointSmooth F C q v hq hv)

theorem actualChartMetricRateSymmetric {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (q v : ℝ → Vec (Fin n)) (t : ℝ)
    (hqt : q t∈C.U) (hvt : v t≠0)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v ((-2:ℝ) • spray (chartEnergy F C) (q t) (v t)) t) :
    (chartMetricRate (chartEnergy F C) (q t) (v t)).transpose=
      chartMetricRate (chartEnergy F C) (q t) (v t) := by
  let L := chartEnergy F C
  have hL := actualChartEnergyJointSmooth F C (q t) (v t) hqt hvt
  have hnearQ : ∀ᶠ s in nhds t, q s∈C.U :=
    hq.continuousAt.eventually (C.openU.mem_nhds hqt)
  have hnearV : ∀ᶠ s in nhds t, v s≠0 :=
    hv.continuousAt.eventually (isOpen_compl_singleton.mem_nhds hvt)
  ext i j
  have h1 := chartMetricEntryAlongGeodesic L q v t i j hq hv hL
  have h2 := chartMetricEntryAlongGeodesic L q v t j i hq hv hL
  have he : (fun s => gMatrix L (q s) (v s) i j)=ᶠ[nhds t]
      (fun s => gMatrix L (q s) (v s) j i) := by
    filter_upwards [hnearQ,hnearV] with s hsQ hsV
    exact localVelocityHessianSymm L (q s) (v s) i j
      (actualChartEnergyJointSmooth F C (q s) (v s) hsQ hsV)
  exact h2.unique (h1.congr_of_eventuallyEq he.symm)

theorem actualCanonicalMetricAlongGeodesic {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (q v : ℝ → Vec (Fin n)) (t : ℝ)
    (hqt : q t∈C.U) (hvt : v t≠0)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v ((-2:ℝ) • spray (chartEnergy F C) (q t) (v t)) t) :
    let L := chartEnergy F C
    let G := gMatrix L (q t) (v t)
    let N := sprayVerticalMatrix L (q t) (v t)
    N.transpose*G+G*N=chartMetricRate L (q t) (v t) := by
  exact metricCompatibilityFromLinearizedEL _ _ _ _
    (actualChartMetricSymmetric F C (q t) (v t) hqt hvt)
    (actualChartMetricRateSymmetric F C q v t hqt hvt hq hv)
    (actualCanonicalConnectionMetricIdentity F C (q t) (v t) hqt hvt)

end
end HomogeneousRanders
