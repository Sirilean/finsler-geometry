import HomogeneousRanders.CanonicalCurvatureSelfAdjoint

/-!
# Actual self-adjoint curvature along the original geodesic

The chart mixed matrix S, metric matrix G and connection N have
their actual time derivatives. Differentiate GN-NᵀG=S-Sᵀ
entry by entry on a slit chart neighborhood. Combine the genuine
canonical zeroth coefficient and curvature decomposition to obtain
self-adjointness of the actual curvature operator.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology
open scoped BigOperators

theorem mixedMatrixEntryAlongGeodesic {n : ℕ}
    (L : LocalL n) (q v : ℝ → Vec (Fin n)) (t : ℝ) (i j : Fin n)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v ((-2:ℝ) • spray L (q t) (v t)) t)
    (hL : ContDiffAt ℝ ∞ (Function.uncurry L) (q t,v t)) :
    HasDerivAt (fun s => chartMixedMatrix L (q s) (v s) i j)
      (chartMixedRate L (q t) (v t) i j) t := by
  let f := fun z : Vec (Fin n) × Vec (Fin n) => mixedXY L z.1 z.2 i j
  have h1 := localSmoothPartialY L (q t) (v t) hL i
  have hs := localSmoothPartialX (fun a b => dY L a b i) (q t) (v t) h1 j
  have hdiff : DifferentiableAt ℝ f (q t,v t) := hs.differentiableAt (by simp)
  have hd := hdiff.hasFDerivAt.comp_hasDerivAt t (hq.prodMk hv)
  rw [splitProductDerivative f (q t) (v t) _ _ (hs.differentiableAt (by simp)),
    derivativeCoordinateExpansion,derivativeCoordinateExpansion] at hd
  convert hd using 1
  unfold chartMixedRate dX dY f
  simp only [Pi.smul_apply,smul_eq_mul,neg_mul]
  have h : (∑ k, -(2*spray L (q t) (v t) k)*
      fderiv ℝ (fun p => mixedXY L (q t) p i j) (v t) (localBasis k)) =
      -(∑ k, 2*fderiv ℝ (fun p => mixedXY L (q t) p i j) (v t) (localBasis k)*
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

theorem actualCanonicalSkewConnection {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) :
    let L := chartEnergy F C
    let G := gMatrix L q v
    let N := sprayVerticalMatrix L q v
    let S := chartMixedMatrix L q v
    G*N-N.transpose*G=S-S.transpose := by
  let L := chartEnergy F C
  let G := gMatrix L q v
  let N := sprayVerticalMatrix L q v
  let S := chartMixedMatrix L q v
  let Gd := chartMetricRate L q v
  have h := actualCanonicalConnectionMetricIdentity F C q v hq hv
  have hG := actualChartMetricSymmetric F C q v hq hv
  have hGd : Gd.transpose=Gd := by
    -- Entry symmetry of the Hessian persists locally in both chart
    -- variables, so its directional rate is symmetric.
    let qcurve := fun t : ℝ => q+t • v
    let vcurve := fun t : ℝ => v+t • ((-2:ℝ) • spray L q v)
    have hq' := affineHasDerivAt q v 0
    have hv' := affineHasDerivAt v ((-2:ℝ) • spray L q v) 0
    have hq0 : qcurve 0=q := by simp [qcurve]
    have hv0 : vcurve 0=v := by simp [vcurve]
    have hs : (chartMetricRate L (qcurve 0) (vcurve 0)).transpose=
        chartMetricRate L (qcurve 0) (vcurve 0) :=
      actualChartMetricRateSymmetric F C qcurve vcurve 0
        (by rwa [hq0]) (by rwa [hv0])
        (by simpa [qcurve,hv0] using hq')
        (by simpa [vcurve,hq0,hv0] using hv')
    simpa [hq0,hv0] using hs
  have hm := metricCompatibilityFromLinearizedEL G Gd S N hG hGd h
  change G*N-N.transpose*G=S-S.transpose
  change (2:ℝ) • (G*N)=Gd+S-S.transpose at h
  rw [←hm] at h
  ext i j
  have he := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => X i j) h
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.sub_apply] at he ⊢
  linarith

theorem actualCanonicalCurvatureSelfAdjointAlongGeodesic {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (q v : ℝ → Vec (Fin n)) (t : ℝ)
    (hqt : q t∈C.U) (hvt : v t≠0)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v ((-2:ℝ) • spray (chartEnergy F C) (q t) (v t)) t) :
    let L := chartEnergy F C
    let G := gMatrix L (q t) (v t)
    let R := curvatureMatrix L (q t) (v t)
    (G*R).transpose=G*R := by
  let L := chartEnergy F C
  let G := fun s => gMatrix L (q s) (v s)
  let N := fun s => sprayVerticalMatrix L (q s) (v s)
  let S := fun s => chartMixedMatrix L (q s) (v s)
  let Gd := chartMetricRate L (q t) (v t)
  let Nd := sprayVerticalRate L (q t) (v t)
  let Sd := chartMixedRate L (q t) (v t)
  let T := chartBaseHessian L (q t) (v t)
  let R := curvatureMatrix L (q t) (v t)
  have hL := actualChartEnergyJointSmooth F C (q t) (v t) hqt hvt
  have hSpr := actualCanonicalSpraySmooth F C (q t) (v t) hqt hvt
  have hG := actualChartMetricSymmetric F C (q t) (v t) hqt hvt
  have hGd := actualChartMetricRateSymmetric F C q v t hqt hvt hq hv
  have hT : T.transpose=T := by ext i j; exact localBaseHessianSymm L (q t) (v t) j i hL
  have hmetric := actualCanonicalMetricAlongGeodesic F C q v t hqt hvt hq hv
  have hGder : ∀ i j, HasDerivAt (fun s => G s i j) (Gd i j) t :=
    fun i j => chartMetricEntryAlongGeodesic L q v t i j hq hv hL
  have hNder : ∀ i j, HasDerivAt (fun s => N s i j) (Nd i j) t := by
    intro i j
    exact verticalEntryDerivativeAlongGeodesic L q v t i j hq hv
      ((localSmoothPartialY (sprayComp L i) (q t) (v t) ((contDiffAt_pi.1 hSpr) i) j).differentiableAt (by simp))
  have hSder : ∀ i j, HasDerivAt (fun s => S s i j) (Sd i j) t :=
    fun i j => mixedMatrixEntryAlongGeodesic L q v t i j hq hv hL
  have hnearQ : ∀ᶠ s in nhds t, q s∈C.U :=
    hq.continuousAt.eventually (C.openU.mem_nhds hqt)
  have hnearV : ∀ᶠ s in nhds t, v s≠0 :=
    hv.continuousAt.eventually (isOpen_compl_singleton.mem_nhds hvt)
  have hskewd : Gd*N t+G t*Nd-(Nd.transpose*G t+(N t).transpose*Gd)=Sd-Sd.transpose := by
    ext i j
    have h1 := HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ => (hGder i k).mul (hNder k j))
    have h2 := HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ => (hNder k i).mul (hGder k j))
    have hright := (hSder i j).sub (hSder j i)
    have he : (fun s => (S s) i j-(S s) j i) =ᶠ[nhds t]
        (fun s => ∑ k, G s i k*N s k j-∑ k, N s k i*G s k j) := by
      filter_upwards [hnearQ,hnearV] with s hQs hVs
      have h := actualCanonicalSkewConnection F C (q s) (v s) hQs hVs
      exact (congrFun (congrFun h i) j).symm
    have h := (h1.sub h2).unique (hright.congr_of_eventuallyEq he.symm)
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_add_distrib] at h ⊢
    exact h
  have hR : G t*R=Sd-T-G t*Nd-G t*N t*N t := by
    have hb := actualCanonicalBaseCoefficient F C (q t) (v t) hqt hvt
    unfold R
    rw [actualCanonicalCurvatureDecomposition]
    change G t*((2:ℝ) • sprayBaseMatrix L (q t) (v t)-Nd-N t*N t)=_
    rw [Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_smul,←Matrix.mul_assoc,hb]
  exact curvatureSymmetryFromCanonicalCoefficients (G t) Gd (N t) Nd (S t) Sd T R
    hG hGd hT hmetric.symm hskewd hR

end
end HomogeneousRanders
