import HomogeneousRanders.LocalScalarCurvatureFunction

/-!
# Normal scalar Jacobi Gram without a chosen parallel frame

For the actual metric-compatible connection, put U=s DJ-s'J.
The scalar Jacobi equations give D U=0 and U(0)=0, so its positive
metric norm is identically zero. For small positive time J/s is
parallel. Its initial limit is J'(0), yielding the exact Gram
factor s² without needing to postulate a parallel orthonormal frame.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped BigOperators

def covariantFieldValue {n : ℕ} (N : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (J : ℝ → Vec (Fin n)) (t : ℝ) : Vec (Fin n) :=
  deriv J t+matrixAct (N t) (J t)

theorem scalarJacobiParallelCombination {n : ℕ}
    (N : ℝ → Matrix (Fin n) (Fin n) ℝ) (J : ℝ → Vec (Fin n))
    (s d κ : ℝ → ℝ) (t : ℝ)
    (hJ : HasDerivAt J (deriv J t) t)
    (hD : HasDerivAt (covariantFieldValue N J)
      (-matrixAct (N t) (covariantFieldValue N J t)-κ t • J t) t)
    (hs : HasDerivAt s (d t) t) (hd : HasDerivAt d (-κ t*s t) t) :
    let U := fun r => s r • covariantFieldValue N J r-d r • J r
    HasDerivAt U (-matrixAct (N t) (U t)) t := by
  have h := (hs.smul hD).sub (hd.smul hJ)
  convert h using 1
  rw [matrixActSubVector,matrixActSmulVector,matrixActSmulVector]
  simp only [covariantFieldValue,matrixActAddActual]
  funext i
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,smul_eq_mul]
  ring

theorem scalarJacobiCombinationZero {n : ℕ}
    (G N : ℝ → Matrix (Fin n) (Fin n) ℝ) (J : ℝ → Vec (Fin n))
    (s d κ : ℝ → ℝ) (ε : ℝ) (hε : 0<ε)
    (hJ0 : J 0=0) (hs0 : s 0=0)
    (hG : ∀ t∈Set.Ioo (-ε) ε, ∀ i j,
      HasDerivAt (fun r => G r i j) (((N t).transpose*G t+G t*N t) i j) t)
    (hpos : ∀ t∈Set.Ioo (-ε) ε, ∀ u, u≠0 → 0<bilinear (G t) u u)
    (hJ : ∀ t∈Set.Ioo (-ε) ε, HasDerivAt J (deriv J t) t)
    (hD : ∀ t∈Set.Ioo (-ε) ε, HasDerivAt (covariantFieldValue N J)
      (-matrixAct (N t) (covariantFieldValue N J t)-κ t • J t) t)
    (hs : ∀ t∈Set.Ioo (-ε) ε, HasDerivAt s (d t) t)
    (hd : ∀ t∈Set.Ioo (-ε) ε, HasDerivAt d (-κ t*s t) t) :
    ∀ t∈Set.Ico 0 ε, s t • covariantFieldValue N J t=d t • J t := by
  let U := fun r => s r • covariantFieldValue N J r-d r • J r
  have hU0 : U 0=0 := by simp [U,hs0,hJ0]
  have hU : ∀ t∈Set.Ioo (-ε) ε, HasDerivAt U (-matrixAct (N t) (U t)) t :=
    fun t ht => scalarJacobiParallelCombination N J s d κ t (hJ t ht) (hD t ht) (hs t ht) (hd t ht)
  let M := fun r => bilinear (G r) (U r) (U r)
  have hM : ∀ t∈Set.Ioo (-ε) ε, HasDerivAt M 0 t :=
    fun t ht => parallelMetricDerivativeZero G (N t) U U t (hG t ht) (hU t ht) (hU t ht)
  intro t ht
  have hMc := zeroDerivativeOnInterval M 0 t ht.1
    (fun r hr => hM r ⟨by linarith [hr.1],hr.2.trans_lt ht.2⟩)
  have hM0 : M 0=0 := by simp [M,hU0,bilinear]
  have hMt : M t=0 := hMc.symm.trans hM0
  have hUt : U t=0 := by
    by_contra hne
    have h := hpos t ⟨by linarith [ht.1],ht.2⟩ (U t) hne
    exact (ne_of_gt h) hMt
  exact sub_eq_zero.mp hUt

theorem scalarJacobiQuotientParallel {n : ℕ}
    (N : ℝ → Matrix (Fin n) (Fin n) ℝ) (J : ℝ → Vec (Fin n))
    (s d : ℝ → ℝ) (t : ℝ) (hst : s t≠0)
    (hs : HasDerivAt s (d t) t) (hJ : HasDerivAt J (deriv J t) t)
    (hrel : s t • covariantFieldValue N J t=d t • J t) :
    let U := fun r => (s r)⁻¹ • J r
    HasDerivAt U (-matrixAct (N t) (U t)) t := by
  have h := (hs.inv hst).smul hJ
  convert h using 1
  rw [matrixActSmulVector]
  have he := congrArg (fun z => (s t)⁻¹ • z) hrel
  dsimp only at he
  rw [smul_smul,inv_mul_cancel₀ hst,one_smul,smul_smul] at he
  have hJrel : deriv J t=((s t)⁻¹*d t) • J t-matrixAct (N t) (J t) := by
    unfold covariantFieldValue at he
    exact eq_sub_of_add_eq he
  rw [hJrel]
  funext i
  simp only [Pi.inv_apply,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,smul_eq_mul]
  field_simp [hst]
  ring

/-- Initial normalized quotient limit follows directly from the
actual derivatives J'(0) and s'(0)=1. -/
theorem zeroInitialQuotientLimit {n : ℕ} (J : ℝ → Vec (Fin n))
    (s : ℝ → ℝ) (Jd : Vec (Fin n)) (hJ0 : J 0=0) (hs0 : s 0=0)
    (hJ : HasDerivAt J Jd 0) (hs : HasDerivAt s 1 0) :
    Tendsto (fun t => (s t)⁻¹ • J t) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds Jd) := by
  let l := nhdsWithin (0:ℝ) (Set.Ioi 0)
  have hJlim : Tendsto (fun t : ℝ => t⁻¹ • J t) l (nhds Jd) := by
    simpa [hJ0] using hJ.tendsto_slope_zero_right
  have hslim : Tendsto (fun t : ℝ => t⁻¹*s t) l (nhds 1) := by
    simpa [hs0,smul_eq_mul] using hs.tendsto_slope_zero_right
  have h := (hslim.inv₀ (by norm_num : (1:ℝ)≠0)).smul hJlim
  have he : (fun t : ℝ => (t⁻¹*s t)⁻¹ • (t⁻¹ • J t)) =ᶠ[l]
      (fun t => (s t)⁻¹ • J t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [smul_smul, mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel₀ (ne_of_gt ht),mul_one]
  simpa using h.congr' he

end
end HomogeneousRanders
