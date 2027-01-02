import HomogeneousRanders.CompactUnitTangent

/-! Exact energy preservation for the actual canonical spray, using
Euler's identity and its Euler--Lagrange momentum derivative. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped BigOperators

theorem actualChartEnergyEuler {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) :
    (∑ i, dY (chartEnergy F C) q v i*v i)=2*chartEnergy F C q v := by
  let L := chartEnergy F C
  have h := energyEulerActual F (C.X q) (fderiv ℝ C.X q v)
    (C.sphereImage q hq) (C.tangentImage q hq v) (chartTangentNonzero C q v hq hv)
  have hd := congrArg (fun A : Vec (Fin n) →L[ℝ] ℝ => A v) (chartEnergyFirstDerivative F C q v hq hv)
  have he : fderiv ℝ (chartEnergy F C q) v v = 2*chartEnergy F C q v := hd.trans h
  clear h
  have h := he
  rw [derivativeCoordinateExpansion] at h
  change (∑ i, v i*dY L q v i)=2*L q v at h
  simpa only [mul_comm] using h

theorem actualChartEulerLagrangePair {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (q v : ℝ → Vec (Fin n)) (t : ℝ)
    (hq : q t∈C.U) (hv : v t≠0)
    (hqd : HasDerivAt q (v t) t)
    (hvd : HasDerivAt v ((-2:ℝ) • spray (chartEnergy F C) (q t) (v t)) t) :
    ∀ i, HasDerivAt (fun r => dY (chartEnergy F C) (q r) (v r) i)
      (dX (chartEnergy F C) (q t) (v t) i) t := by
  intro i
  let L := chartEnergy F C
  have hL := actualChartEnergyJointSmooth F C (q t) (v t) hq hv
  have hd := chartMomentumEntryDerivative L q v t i hqd
    (by simpa only [hvd.deriv] using hvd) hL
  have he := congrFun (sprayForceIdentity L (q t) (v t)
    (actualChartMatrixDet F C (q t) (v t) hq hv)) i
  rw [hvd.deriv] at hd
  change HasDerivAt (fun r => dY L (q r) (v r) i)
    ((∑ j, mixedXY L (q t) (v t) i j*v t j)+
      matrixAct (gMatrix L (q t) (v t)) ((-2:ℝ) • spray L (q t) (v t)) i) t at hd
  rw [he] at hd
  unfold elForce at hd
  convert hd using 1
  simp only [Pi.neg_apply,L]
  ring

theorem actualChartEnergyDerivativeZero {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (q v : ℝ → Vec (Fin n)) (t : ℝ)
    (hq : q t∈C.U) (hv : v t≠0)
    (hqd : HasDerivAt q (v t) t)
    (hvd : HasDerivAt v ((-2:ℝ) • spray (chartEnergy F C) (q t) (v t)) t) :
    HasDerivAt (fun r => chartEnergy F C (q r) (v r)) 0 t := by
  let L := chartEnergy F C
  let E := fun r => L (q r) (v r)
  let a := (-2:ℝ) • spray L (q t) (v t)
  let b := (∑ i, v t i*dX L (q t) (v t) i)+
    (∑ i, a i*dY L (q t) (v t) i)
  have hL := (actualChartEnergyJointSmooth F C (q t) (v t) hq hv).differentiableAt (by simp)
  have hE := hL.hasFDerivAt.comp_hasDerivAt t (hqd.prodMk hvd)
  rw [splitProductDerivative _ (q t) (v t) _ _ hL,
    derivativeCoordinateExpansion,derivativeCoordinateExpansion] at hE
  have hE' : HasDerivAt E b t := hE
  have hEL := actualChartEulerLagrangePair F C q v t hq hv hqd hvd
  have hvi : ∀ i, HasDerivAt (fun r => v r i) (a i) t :=
    fun i => (ContinuousLinearMap.proj i : Vec (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hvd
  have hsum := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => (hEL i).mul (hvi i))
  have hsum' : HasDerivAt (fun r => ∑ i, dY L (q r) (v r) i*v r i) b t := by
    convert hsum using 1
    unfold b
    rw [Finset.sum_add_distrib]
    simp only [mul_comm,L]
  have he : (fun r => ∑ i, dY L (q r) (v r) i*v r i)=ᶠ[nhds t]
      (fun r => 2*E r) := by
    filter_upwards [hqd.continuousAt.eventually (C.openU.mem_nhds hq),
      hvd.continuousAt.eventually_ne hv] with r hr hvr
    exact actualChartEnergyEuler F C (q r) (v r) hr hvr
  have hb := (hsum'.congr_of_eventuallyEq he.symm).unique (hE'.const_mul 2)
  have hb0 : b=0 := by linarith
  rwa [hb0] at hE'

end
end HomogeneousRanders
