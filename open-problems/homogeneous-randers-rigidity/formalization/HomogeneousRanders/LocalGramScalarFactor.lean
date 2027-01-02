import HomogeneousRanders.LocalNormalJacobiGram

/-! A genuine local scalar Gram factor for all normal Jacobi fields,
without assuming a parallel frame or any scalar Gram identity. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped BigOperators

theorem bilinearSmulSecondActual {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (a : ℝ) (u v : Vec (Fin n)) :
    bilinear G u (a • v)=a*bilinear G u v := by
  unfold bilinear
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem localScalarGramFactor {n : ℕ}
    (G N : ℝ → Matrix (Fin n) (Fin n) ℝ) (J K : ℝ → Vec (Fin n))
    (s d κ : ℝ → ℝ) (ε δ : ℝ) (hδ : 0<δ) (hδε : δ≤ε)
    (hJ0 : J 0=0) (hK0 : K 0=0) (hs0 : s 0=0) (hd0 : d 0=1)
    (hG : ∀ t∈Set.Ioo (-ε) ε, ∀ i j,
      HasDerivAt (fun r => G r i j) (((N t).transpose*G t+G t*N t) i j) t)
    (hpos : ∀ t∈Set.Ioo (-ε) ε, ∀ u, u≠0 → 0<bilinear (G t) u u)
    (hJ : ∀ t∈Set.Ioo (-ε) ε, HasDerivAt J (deriv J t) t)
    (hK : ∀ t∈Set.Ioo (-ε) ε, HasDerivAt K (deriv K t) t)
    (hDJ : ∀ t∈Set.Ioo (-ε) ε, HasDerivAt (covariantFieldValue N J)
      (-matrixAct (N t) (covariantFieldValue N J t)-κ t • J t) t)
    (hDK : ∀ t∈Set.Ioo (-ε) ε, HasDerivAt (covariantFieldValue N K)
      (-matrixAct (N t) (covariantFieldValue N K t)-κ t • K t) t)
    (hs : ∀ t∈Set.Ioo (-ε) ε, HasDerivAt s (d t) t)
    (hd : ∀ t∈Set.Ioo (-ε) ε, HasDerivAt d (-κ t*s t) t)
    (hspos : ∀ t∈Set.Ioo 0 δ, 0<s t) :
    ∀ t∈Set.Ioo 0 δ, bilinear (G t) (J t) (K t)=
      s t^2*bilinear (G 0) (deriv J 0) (deriv K 0) := by
  have hε : 0<ε := hδ.trans_le hδε
  have h0 : (0:ℝ)∈Set.Ioo (-ε) ε := ⟨by linarith,hε⟩
  have hjrel := scalarJacobiCombinationZero G N J s d κ ε hε hJ0 hs0 hG hpos hJ hDJ hs hd
  have hkrel := scalarJacobiCombinationZero G N K s d κ ε hε hK0 hs0 hG hpos hK hDK hs hd
  let U := fun r => (s r)⁻¹ • J r
  let V := fun r => (s r)⁻¹ • K r
  let B := fun r => bilinear (G r) (U r) (V r)
  have hB : ∀ t∈Set.Ioo 0 δ, HasDerivAt B 0 t := by
    intro t ht
    have htε : t∈Set.Ioo (-ε) ε := ⟨by linarith [ht.1], ht.2.trans_le hδε⟩
    have hrel : t∈Set.Ico 0 ε := ⟨ht.1.le,htε.2⟩
    exact parallelMetricDerivativeZero G (N t) U V t (hG t htε)
      (scalarJacobiQuotientParallel N J s d t (ne_of_gt (hspos t ht))
        (hs t htε) (hJ t htε) (hjrel t hrel))
      (scalarJacobiQuotientParallel N K s d t (ne_of_gt (hspos t ht))
        (hs t htε) (hK t htε) (hkrel t hrel))
  let l := nhdsWithin (0:ℝ) (Set.Ioi 0)
  have hU : Tendsto U l (nhds (deriv J 0)) :=
    zeroInitialQuotientLimit J s _ hJ0 hs0 (hJ 0 h0) (by simpa [hd0] using hs 0 h0)
  have hV : Tendsto V l (nhds (deriv K 0)) :=
    zeroInitialQuotientLimit K s _ hK0 hs0 (hK 0 h0) (by simpa [hd0] using hs 0 h0)
  have hlim : Tendsto B l (nhds (bilinear (G 0) (deriv J 0) (deriv K 0))) := by
    unfold B bilinear
    apply tendsto_finset_sum
    intro i hi
    apply tendsto_finset_sum
    intro j hj
    exact (((hG 0 h0 i j).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
      ((continuous_apply i).continuousAt.tendsto.comp hU)).mul
      ((continuous_apply j).continuousAt.tendsto.comp hV)
  intro t ht
  have hconst : ∀ r∈Set.Ioo 0 δ, B r=B t := by
    intro r hr
    by_cases hrt : r≤t
    · exact zeroDerivativeOnInterval B r t hrt
        (fun a ha => hB a ⟨hr.1.trans_le ha.1,ha.2.trans_lt ht.2⟩)
    · exact (zeroDerivativeOnInterval B t r (le_of_not_ge hrt)
        (fun a ha => hB a ⟨ht.1.trans_le ha.1,ha.2.trans_lt hr.2⟩)).symm
  have he : B =ᶠ[l] fun _ => B t := by
    filter_upwards [self_mem_nhdsWithin,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds hδ)] with r hr hrd
    exact hconst r ⟨hr,hrd⟩
  have hlim' : Tendsto B l (nhds (B t)) := tendsto_const_nhds.congr' he.symm
  have hBt := tendsto_nhds_unique hlim' hlim
  have hsne := ne_of_gt (hspos t ht)
  have hJU : J t=s t • U t := by simp [U,smul_smul,hsne]
  have hKV : K t=s t • V t := by simp [V,smul_smul,hsne]
  rw [hJU,hKV,bilinearSmulFirst,bilinearSmulSecondActual]
  change s t*(s t*B t)=_
  rw [hBt]
  ring

end
end HomogeneousRanders
