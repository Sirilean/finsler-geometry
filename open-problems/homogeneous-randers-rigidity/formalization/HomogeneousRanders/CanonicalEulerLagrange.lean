import HomogeneousRanders.CanonicalSpraySmooth

/-!
# Actual Euler--Lagrange momentum equation

The geodesic equation in the original UnitGeodesic definition uses
the canonical spray computed from the original chart energy.
Multiplying by the actual invertible g and applying the product
chain rule yields d/dt (L_y)=L_x. This is the exact starting point
for Noether conservation and the normal Jacobi calculation.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open scoped BigOperators

theorem sprayForceIdentity {n : ℕ} (L : LocalL n) (q v : Vec (Fin n))
    (hdet : (gMatrix L q v).det≠0) :
    matrixAct (gMatrix L q v) ((-2:ℝ) • spray L q v)= -elForce L q v := by
  let A := gMatrix L q v
  let b := elForce L q v
  have he : spray L q v=(1/2:ℝ) • matrixAct A⁻¹ b := rfl
  rw [he,smul_smul]
  norm_num
  change matrixAct A (-matrixAct A⁻¹ b) = -b
  rw [←neg_one_smul ℝ (matrixAct A⁻¹ b),matrixActSmulVector,←matrixActMulActual,Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet),
    matrixActOne]
  simp

theorem chartMomentumEntryDerivative {n : ℕ} (L : LocalL n)
    (q v : ℝ → Vec (Fin n)) (t : ℝ) (i : Fin n)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v (deriv v t) t)
    (hL : ContDiffAt ℝ ∞ (Function.uncurry L) (q t,v t)) :
    HasDerivAt (fun s => dY L (q s) (v s) i)
      ((∑ j, mixedXY L (q t) (v t) i j*v t j)+
        (∑ j, gMatrix L (q t) (v t) i j*deriv v t j)) t := by
  let f := fun z : Vec (Fin n) × Vec (Fin n) => dY L z.1 z.2 i
  have hf : DifferentiableAt ℝ f (q t,v t) :=
    (localSmoothPartialY L (q t) (v t) hL i).differentiableAt (by simp)
  have h := hf.hasFDerivAt.comp_hasDerivAt t (hq.prodMk hv)
  rw [splitProductDerivative f (q t) (v t) _ _ hf,
    derivativeCoordinateExpansion,derivativeCoordinateExpansion] at h
  convert h using 1
  unfold f mixedXY gMatrix
  apply congrArg₂ (·+·) <;> apply Finset.sum_congr rfl <;> intro j hj <;> ring

theorem actualChartEulerLagrange {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (q : ℝ → Vec (Fin n)) (t : ℝ)
    (hq : q t∈C.U) (hv : deriv q t≠0)
    (hqd : HasDerivAt q (deriv q t) t)
    (hvd : HasDerivAt (deriv q) (deriv (deriv q) t) t)
    (hgeo : deriv (deriv q) t=(-2:ℝ) • spray (chartEnergy F C) (q t) (deriv q t)) :
    ∀ i, HasDerivAt (fun s => dY (chartEnergy F C) (q s) (deriv q s) i)
      (dX (chartEnergy F C) (q t) (deriv q t) i) t := by
  intro i
  let L := chartEnergy F C
  have hL := actualChartEnergyJointSmooth F C (q t) (deriv q t) hq hv
  have hd := chartMomentumEntryDerivative L q (deriv q) t i hqd hvd hL
  have hdet := actualChartMatrixDet F C (q t) (deriv q t) hq hv
  have hforce := sprayForceIdentity L (q t) (deriv q t) hdet
  have hentry := congrFun hforce i
  rw [hgeo] at hd
  change HasDerivAt (fun s => dY L (q s) (deriv q s) i)
      ((∑ j, mixedXY L (q t) (deriv q t) i j*deriv q t j)+
        matrixAct (gMatrix L (q t) (deriv q t))
          ((-2:ℝ) • spray L (q t) (deriv q t)) i) t at hd
  rw [hentry] at hd
  change HasDerivAt (fun s => dY L (q s) (deriv q s) i)
      ((∑ j, mixedXY L (q t) (deriv q t) i j*deriv q t j)-
        elForce L (q t) (deriv q t) i) t at hd
  unfold elForce at hd
  convert hd using 1; ring

/-- Along an actual coordinate geodesic, a variation satisfying the
differentiated energy invariance relation has constant momentum
derivative. The actual one-parameter isometry must still supply
the invariance relation by its joint smooth action. -/
theorem noetherDerivativeFromActualEL {n : ℕ}
    (L : LocalL n) (q v J : ℝ → Vec (Fin n)) (t : ℝ)
    (hEL : ∀ i, HasDerivAt (fun s => dY L (q s) (v s) i)
      (dX L (q t) (v t) i) t)
    (hJ : ∀ i, HasDerivAt (fun s => J s i) (deriv J t i) t)
    (hInv : (∑ i, dX L (q t) (v t) i*J t i)+
      (∑ i, dY L (q t) (v t) i*deriv J t i)=0) :
    HasDerivAt (fun s => ∑ i, dY L (q s) (v s) i*J s i) 0 t := by
  have hp := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => (hEL i).mul (hJ i))
  rw [Finset.sum_add_distrib] at hp
  simpa [hInv] using hp

end
end HomogeneousRanders
