import Mathlib.Analysis.Calculus.Deriv.Prod
import HomogeneousRanders.JacobiScalar

/-!
# Coordinate covariant reduction of the Jacobi equation

The curvature matrix is the actual canonical spray expression from
Geometry. Along a geodesic the directional derivative of N is computed
by the chain rule with q'=v, v'=-2G. Thus the curvature is exactly
2G_x-N'-N² and not a separate stipulated operator.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators

def sprayBaseMatrix {n : ℕ} (L : LocalL n) (q v : Vec (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => dX (sprayComp L i) q v j

def sprayVerticalMatrix {n : ℕ} (L : LocalL n) (q v : Vec (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => dY (sprayComp L i) q v j

def sprayVerticalRate {n : ℕ} (L : LocalL n) (q v : Vec (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    (∑ k, v k*dX (fun p w => dY (sprayComp L i) p w j) q v k)-
    (∑ k, 2*spray L q v k*dY (fun p w => dY (sprayComp L i) p w j) q v k)

theorem actualCanonicalCurvatureDecomposition {n : ℕ}
    (L : LocalL n) (q v : Vec (Fin n)) :
    curvatureMatrix L q v=
      (2:ℝ) • sprayBaseMatrix L q v - sprayVerticalRate L q v -
        sprayVerticalMatrix L q v * sprayVerticalMatrix L q v := by
  ext i j
  simp only [curvatureMatrix,sprayBaseMatrix,sprayVerticalRate,
    sprayVerticalMatrix,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  ring

theorem basisExpansion {n : ℕ} (u : Vec (Fin n)) :
    (∑ i, u i • localBasis i)=u := by
  classical
  funext j
  simp [localBasis,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite]

theorem derivativeCoordinateExpansion {n : ℕ} (A : Vec (Fin n) →L[ℝ] ℝ)
    (u : Vec (Fin n)) :
    A u=∑ i, u i*A (localBasis i) := by
  conv_lhs => rw [← basisExpansion u,map_sum]
  simp only [map_smul,smul_eq_mul]

theorem matrixActAddActual {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : Vec (Fin n)) :
    matrixAct A (u+v)=matrixAct A u+matrixAct A v := by
  funext i
  simp [matrixAct,mul_add,Finset.sum_add_distrib]

theorem matrixActSubActual {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (u : Vec (Fin n)) :
    matrixAct (A-B) u=matrixAct A u-matrixAct B u := by
  funext i
  simp [matrixAct,sub_mul,Finset.sum_sub_distrib]

theorem matrixActSmulActual {n : ℕ} (a : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (u : Vec (Fin n)) :
    matrixAct (a • A) u=a • matrixAct A u := by
  funext i
  simp only [matrixAct,Matrix.smul_apply,smul_eq_mul,Pi.smul_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem matrixActMulActual {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (u : Vec (Fin n)) :
    matrixAct (A*B) u=matrixAct A (matrixAct B u) := by
  funext i
  simp only [matrixAct,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- Chain rule for a scalar function on the coordinate tangent bundle;
the two partial derivatives are its actual separate restrictions. -/
theorem splitProductDerivative {n : ℕ} (f : Vec (Fin n) × Vec (Fin n) → ℝ)
    (q v u w : Vec (Fin n))
    (h : DifferentiableAt ℝ f (q,v)) :
    fderiv ℝ f (q,v) (u,w)=
      fderiv ℝ (fun p => f (p,v)) q u+
      fderiv ℝ (fun p => f (q,p)) v w := by
  let A := fderiv ℝ f (q,v)
  have hl : HasFDerivAt (fun p : Vec (Fin n) => (p,v))
      ((ContinuousLinearMap.id ℝ _).prod 0) q := by
    simpa using (hasFDerivAt_id q).prodMk (hasFDerivAt_const v q)
  have hr : HasFDerivAt (fun p : Vec (Fin n) => (q,p))
      ((0 : Vec (Fin n) →L[ℝ] Vec (Fin n)).prod (ContinuousLinearMap.id ℝ _)) v := by
    simpa using (hasFDerivAt_const q v).prodMk (hasFDerivAt_id v)
  have hld := (h.hasFDerivAt.comp q hl).fderiv
  have hrd := (h.hasFDerivAt.comp v hr).fderiv
  simp only [Function.comp_def] at hld hrd
  rw [hld,hrd]
  change A (u,w)=A (u,0)+A (0,w)
  rw [←map_add]
  congr 1
  simp

/-- Given the actual differentiability of the spray vertical restriction
and actual geodesic equations, its time derivative is exactly the
directional rate used in the curvature formula. -/
theorem verticalEntryDerivativeAlongGeodesic {n : ℕ}
    (L : LocalL n) (q v : ℝ → Vec (Fin n)) (t : ℝ) (i j : Fin n)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v ((-2:ℝ) • spray L (q t) (v t)) t)
    (hN : DifferentiableAt ℝ
      (fun z : Vec (Fin n) × Vec (Fin n) => sprayVerticalMatrix L z.1 z.2 i j)
      (q t,v t)) :
    HasDerivAt (fun s => sprayVerticalMatrix L (q s) (v s) i j)
      (sprayVerticalRate L (q t) (v t) i j) t := by
  let f := fun z : Vec (Fin n) × Vec (Fin n) => sprayVerticalMatrix L z.1 z.2 i j
  have hp := hq.prodMk hv
  have hd : HasDerivAt (fun s => f (q s,v s)) (fderiv ℝ f (q t,v t) (v t,(-2:ℝ) • spray L (q t) (v t))) t := HasFDerivAt.comp_hasDerivAt (l := f) (l' := fderiv ℝ f (q t,v t)) (f := fun s => (q s,v s)) t hN.hasFDerivAt hp
  have he := splitProductDerivative f (q t) (v t) (v t)
    ((-2:ℝ) • spray L (q t) (v t)) hN
  rw [he] at hd
  rw [derivativeCoordinateExpansion,derivativeCoordinateExpansion] at hd
  convert hd using 1
  unfold sprayVerticalRate dX dY f sprayVerticalMatrix
  simp only [Pi.smul_apply,smul_eq_mul,neg_mul]
  rw [Finset.sum_neg_distrib,sub_eq_add_neg]
  rfl

/-- Pure vector form of D²J + R J = 0. The two identities are
the actual spray linearization and curvature decomposition.
The second covariant derivative is J''+2NJ'+N'J+N²J. -/
theorem canonicalJacobiReduction {n : ℕ}
    (L : LocalL n) (q v J Jd Jdd : Vec (Fin n))
    (hlinear : Jdd=(-2:ℝ) •
      (matrixAct (sprayBaseMatrix L q v) J+
       matrixAct (sprayVerticalMatrix L q v) Jd)) :
    Jdd+(2:ℝ) • matrixAct (sprayVerticalMatrix L q v) Jd+
      matrixAct (sprayVerticalRate L q v) J+
      matrixAct (sprayVerticalMatrix L q v)
        (matrixAct (sprayVerticalMatrix L q v) J)+
      matrixAct (curvatureMatrix L q v) J=0 := by
  rw [actualCanonicalCurvatureDecomposition,matrixActSubActual,matrixActSubActual,
    matrixActSmulActual,matrixActMulActual,hlinear]
  simp only [smul_add]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
  ring

end
end HomogeneousRanders
