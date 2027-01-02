import HomogeneousRanders.CovariantJacobi

/-!
# Metric compatibility and scalar normal curvature

The local linearized Euler--Lagrange coefficients give the connection
matrix identity, and polarization gives the scalar operator identity
from the flag equation once canonical self-adjointness is established.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators

/-- Exact metric compatibility identity from the first-order
coefficient 2GN=G'+S-Sᵀ. -/
theorem metricCompatibilityFromLinearizedEL {n : ℕ}
    (G Gd S N : Matrix (Fin n) (Fin n) ℝ)
    (hG : G.transpose=G) (hGd : Gd.transpose=Gd)
    (h : (2:ℝ) • (G*N)=Gd+S-S.transpose) :
    N.transpose*G+G*N=Gd := by
  have ht := congrArg Matrix.transpose h
  simp only [Matrix.transpose_smul,Matrix.transpose_mul,
    Matrix.transpose_sub,Matrix.transpose_add,Matrix.transpose_transpose,hG,hGd] at ht
  ext i j
  have a := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => X i j) h
  have b := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => X i j) ht
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.sub_apply] at a b ⊢
  linarith

theorem bilinearAddFirst {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (u v w : Vec (Fin n)) :
    bilinear G (u+v) w=bilinear G u w+bilinear G v w := by
  simp [bilinear,add_mul,mul_add,Finset.sum_add_distrib]

theorem bilinearAddSecond {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (u v w : Vec (Fin n)) :
    bilinear G u (v+w)=bilinear G u v+bilinear G u w := by
  simp [bilinear,mul_add,Finset.sum_add_distrib]

theorem bilinearSubFirst {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (u v w : Vec (Fin n)) :
    bilinear G (u-v) w=bilinear G u w-bilinear G v w := by
  simp [bilinear,sub_mul,mul_sub,Finset.sum_sub_distrib]

theorem bilinearSmulFirst {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (a : ℝ) (u v : Vec (Fin n)) :
    bilinear G (a • u) v=a*bilinear G u v := by
  unfold bilinear
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem bilinearSymmetric {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : G.transpose=G) (u v : Vec (Fin n)) :
    bilinear G u v=bilinear G v u := by
  unfold bilinear
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have h := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => X i j) hG
  change G j i=G i j at h
  rw [h]
  ring

theorem matrixActSmulVector {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (a : ℝ) (u : Vec (Fin n)) :
    matrixAct R (a • u)=a • matrixAct R u := by
  funext i
  simp only [matrixAct,Pi.smul_apply,smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Polarization of the actual scalar flag equation on the normal
space. The separate self-adjointness and normal-preservation
identities must come from the canonical spray. -/
theorem scalarNormalPolarization {n : ℕ}
    (G R : Matrix (Fin n) (Fin n) ℝ) (v : Vec (Fin n)) (κ : ℝ)
    (hG : G.transpose=G)
    (hself : ∀ u w, bilinear G (matrixAct R u) w=bilinear G u (matrixAct R w))
    (hflag : ∀ u, bilinear G v u=0 →
      bilinear G (matrixAct R u) u=κ*bilinear G u u) :
    ∀ u w, bilinear G v u=0 → bilinear G v w=0 →
      bilinear G (matrixAct R u) w=κ*bilinear G u w := by
  intro u w hu hw
  have huv : bilinear G v (u+w)=0 := by rw [bilinearAddSecond,hu,hw,zero_add]
  have h := hflag (u+w) huv
  simp only [matrixActAddActual,bilinearAddFirst,bilinearAddSecond] at h
  have h1 := hflag u hu
  have h2 := hflag w hw
  have h3 : bilinear G (matrixAct R w) u=bilinear G (matrixAct R u) w := by
    rw [hself w u,bilinearSymmetric G hG w (matrixAct R u)]
  have h4 := bilinearSymmetric G hG w u
  rw [h4] at h
  linarith

theorem scalarNormalOperator {n : ℕ}
    (G R : Matrix (Fin n) (Fin n) ℝ) (v : Vec (Fin n)) (κ : ℝ)
    (hG : G.transpose=G)
    (hpos : ∀ u, u≠0 → 0<bilinear G u u)
    (hself : ∀ u w, bilinear G (matrixAct R u) w=bilinear G u (matrixAct R w))
    (hnormal : ∀ u, bilinear G v u=0 → bilinear G v (matrixAct R u)=0)
    (hflag : ∀ u, bilinear G v u=0 →
      bilinear G (matrixAct R u) u=κ*bilinear G u u) :
    ∀ u, bilinear G v u=0 → matrixAct R u=κ • u := by
  intro u hu
  let w := matrixAct R u-κ • u
  have hw : bilinear G v w=0 := by
    rw [bilinearSymmetric G hG v w]
    unfold w
    rw [bilinearSubFirst,bilinearSmulFirst,
      bilinearSymmetric G hG (matrixAct R u) v,hnormal u hu,
      bilinearSymmetric G hG u v,hu,mul_zero,sub_zero]
  have he := scalarNormalPolarization G R v κ hG hself hflag u w hu hw
  have hww : bilinear G w w=0 := by
    change bilinear G (matrixAct R u-κ • u) w=0
    rw [bilinearSubFirst,bilinearSmulFirst,he,sub_self]
  have hw0 : w=0 := by
    by_contra hn
    have h := hpos w hn
    linarith
  exact sub_eq_zero.mp hw0

end
end HomogeneousRanders
