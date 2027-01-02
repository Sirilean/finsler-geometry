import HomogeneousRanders.ActualContactProbability

/-! Exact radial homogeneity of the true symplectic density.
The radial column has one unscaled fibre derivative while the
other n-1 vertical degrees are multiplied by r. The determinant
calculation gives r^(n-1); all matrices are literal coordinate
Jacobians of a radius chart. This is the shell/contact density
identification at the algebraic radial level. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators

def contactRadialRowScale (n : ℕ) (r : ℝ) :
    Matrix (PhaseIndex n) (PhaseIndex n) ℝ :=
  Matrix.diagonal (Sum.elim (fun _ : Fin n=>1) (fun _ : Fin n=>r))

def contactRadialColumnScale {n : ℕ} (j : PhaseIndex n) (r : ℝ) :
    Matrix (PhaseIndex n) (PhaseIndex n) ℝ :=
  Matrix.diagonal (fun k=>if k=j then r⁻¹ else 1)

theorem contactRadialRowScaleDet (n : ℕ) (r : ℝ) :
    (contactRadialRowScale n r).det=r^n := by
  rw [contactRadialRowScale,Matrix.det_diagonal,Fintype.prod_sum_type]
  simp

theorem contactRadialColumnScaleDet {n : ℕ} (j : PhaseIndex n) (r : ℝ) :
    (contactRadialColumnScale j r).det=r⁻¹ := by
  simp [contactRadialColumnScale,Matrix.det_diagonal,Finset.prod_ite_eq']

theorem contactRadialJacobianAbs {n : ℕ} (hn : 1≤n) (j : PhaseIndex n)
    (A : Matrix (PhaseIndex n) (PhaseIndex n) ℝ) (r : ℝ) (hr : 0<r) :
    |(contactRadialRowScale n r*A*contactRadialColumnScale j r).det|=
      r^(n-1)*|A.det| := by
  rw [Matrix.det_mul,Matrix.det_mul,contactRadialRowScaleDet,contactRadialColumnScaleDet,
    abs_mul,abs_mul,abs_of_pos (pow_pos hr _),abs_of_pos (inv_pos.mpr hr)]
  have hn' : n=(n-1)+1 := by omega
  conv_lhs => rw [show r^n=r^(n-1)*r by rw [←pow_succ,←hn'] ]
  field_simp [hr.ne']

theorem actualContactLocalDensityRadiusScale {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) (r : ℝ) (hr : 0<r) :
    actualChartSymplecticDensity F C (q,r • v)=actualChartSymplecticDensity F C (q,v) := by
  unfold actualChartSymplecticDensity
  rw [chartGScale F C q v hq hv r hr]

/-- At a radial chart point with the radial column based at j,
the actual density times ordinary Jacobian factors exactly into
the contact density at unit radius and r^(n-1). The identity does
not depend on any orientation of the chosen unit coordinates. -/
theorem actualContactRadialDensityFactor {ι : Type*} [Fintype ι] {n : ℕ}
    (hn : 1≤n) (F : SphereMetric ι) (C : SphereChart ι n)
    (q v : Vec (Fin n)) (hq : q∈C.U) (hv : v≠0) (j : PhaseIndex n)
    (A : Matrix (PhaseIndex n) (PhaseIndex n) ℝ) (r : ℝ) (hr : 0<r) :
    |(contactRadialRowScale n r*A*contactRadialColumnScale j r).det| * 
      |(gMatrix (chartEnergy F C) q (r • v)).det|=
    r^(n-1)*(|A.det| * |(gMatrix (chartEnergy F C) q v).det|) := by
  rw [contactRadialJacobianAbs hn j A r hr,chartGScale F C q v hq hv r hr]
  ring

end
end HomogeneousRanders
