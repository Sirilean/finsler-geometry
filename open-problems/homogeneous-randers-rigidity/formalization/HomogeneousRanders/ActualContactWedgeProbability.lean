import HomogeneousRanders.ActualContactAngularBasisDensity

/-! The original contact wedge volume, in its four disjoint actual
coordinate pieces, normalizes to the same full-support invariant
probability previously constructed without any exterior measure
assumption. In particular its fixed factorial and the thickness of
the radial shell cancel. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal BigOperators

def actualContactWedgeMass {m : ℕ} (F : SphereMetric (Fin (m+2)))
    (U : Set (UnitTangent F)) : ℝ≥0∞ :=
  ∑ i : Bool,∑ j : Bool,∫⁻ a in contactShellAngularPiece F i j U,
    let C := contactShellChart (m+1) i
    let s := contactAngularPole j
    let A := fderiv ℝ (contactRadialCoordinateMap F C s) (a.1,Fin.cons 1 a.2)
    let v := contactAngularUnit F C s a.1 a.2
    ENNReal.ofReal |(m.factorial:ℝ)*(A.det*(gMatrix (chartEnergy F C) a.1 v).det)|

theorem contactLocalWedgeAbsoluteDensity {ι : Type*} [Fintype ι] {m : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι (m+1)) (s : ℝ) (hs : s*s=1)
    (q : Vec (Fin (m+1))) (u : Vec (Fin m)) :
    let v := contactAngularUnit F C s q u
    let A := fderiv ℝ (contactRadialCoordinateMap F C s) (q,Fin.cons 1 u)
    ENNReal.ofReal |(m.factorial:ℝ)*(A.det*(gMatrix (chartEnergy F C) q v).det)|=
      (m.factorial:ℝ≥0∞)*contactAngularDensity F C s q u := by
  let v := contactAngularUnit F C s q u
  have atUnit (pole : {t : ℝ // t*t=1}) :
      contactRadialCoordinateMap F C pole.val (q,Fin.cons 1 u)=(q,contactAngularUnit F C pole.val q u) := by
    simp [contactRadialCoordinateMap]
  have hB : contactRadialCoordinateMap F C s (q,Fin.cons 1 u)=(q,v) := atUnit ⟨s,hs⟩
  unfold contactAngularDensity actualChartSymplecticDensity
  dsimp only
  rw [hB,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_mul (abs_nonneg _),
    ENNReal.ofReal_natCast]

theorem actualContactWedgeMassFactor {m : ℕ} (F : SphereMetric (Fin (m+2)))
    (U : Set (UnitTangent F)) (hU : MeasurableSet U) :
    actualContactWedgeMass F U=(m.factorial:ℝ≥0∞)*actualContactAngularMass F U := by
  unfold actualContactWedgeMass actualContactAngularMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  let C := contactShellChart (m+1) i
  let s := contactAngularPole j
  let A := contactShellAngularPiece F i j U
  have hA := contactShellAngularPieceMeasurable F i j U hU
  have hd := actualContactAngularDensityAEMeasurable F C s (contactAngularPoleSq j) A hA
    (by intro a ha;cases i <;> exact mem_univ _)
  rw [←lintegral_const_mul'' _ hd]
  apply setLIntegral_congr_fun hA
  intro a ha
  exact contactLocalWedgeAbsoluteDensity F C s (contactAngularPoleSq j) a.1 a.2

theorem actualContactProbIsNormalizedWedge {m : ℕ} (hm : 0<m)
    (F : SphereMetric (Fin (m+2))) (U : Set (UnitTangent F)) (hU : MeasurableSet U) :
    actualContactProbability F U=(actualContactWedgeMass F univ)⁻¹*actualContactWedgeMass F U := by
  rw [actualContactProbabilityAngularMass hm F U hU,
    actualContactWedgeMassFactor F univ MeasurableSet.univ,actualContactWedgeMassFactor F U hU]
  have h0 : (m.factorial:ℝ≥0∞)≠0 := by exact_mod_cast Nat.factorial_ne_zero m
  have ht : (m.factorial:ℝ≥0∞)≠⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.mul_inv (Or.inl h0) (Or.inl ht),mul_mul_mul_comm,
    ENNReal.inv_mul_cancel h0 ht,one_mul]

end
end HomogeneousRanders
