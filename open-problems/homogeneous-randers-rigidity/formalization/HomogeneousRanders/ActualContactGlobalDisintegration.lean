import HomogeneousRanders.ActualContactAngularShellImage

/-! The four actual product chart pieces give the canonical shell
mass as a universal radial integral times angular contact mass.
This is the genuine global disintegration, on every measurable unit
test set, with no assumed angular measure or choice of shell. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal BigOperators

def actualContactAngularMass {m : ℕ} (F : SphereMetric (Fin (m+2)))
    (U : Set (UnitTangent F)) : ℝ≥0∞ :=
  ∑ i : Bool, ∑ j : Bool, ∫⁻ a in contactShellAngularPiece F i j U,
    contactAngularDensity F (contactShellChart (m+1) i) (contactAngularPole j) a.1 a.2

def actualContactRadialMass (m : ℕ) : ℝ≥0∞ :=
  ∫⁻ r in Icc (1:ℝ) 2,ENNReal.ofReal (r^m)

theorem contactRoundDirectionMeasurable {n : ℕ} :
    Measurable (contactRoundDirection : Vec (Fin n)→Vec (Fin n)) := by
  unfold contactRoundDirection roundLength dot
  fun_prop

theorem contactShellFiberPieceMeasurable {m : ℕ} (F : SphereMetric (Fin (m+2)))
    (i j : Bool) (U : Set (UnitTangent F)) (hU : MeasurableSet U) :
    MeasurableSet (contactShellFiberPiece F i j U) := by
  exact ((contactShellChartDomainMeasurable F i).inter
    ((contactUnitNormalizedPreimageMeasurable F U hU).preimage
      (contactShellChartWriteContinuous i).measurable)).inter
    ((measurableSet_singleton j).preimage (contactHemisphereTagMeasurable.comp
      (contactRoundDirectionMeasurable.comp measurable_snd)))

theorem contactShellFiberPieceDisjoint {m : ℕ} (F : SphereMetric (Fin (m+2)))
    (i : Bool) (U : Set (UnitTangent F)) :
    Disjoint (contactShellFiberPiece F i false U) (contactShellFiberPiece F i true U) := by
  refine Set.disjoint_left.mpr ?_
  intro z h₀ h₁
  have e₀ : contactHemisphereTag (contactRoundDirection z.2)=false := h₀.2
  have e₁ : contactHemisphereTag (contactRoundDirection z.2)=true := h₁.2
  rw [e₀] at e₁
  contradiction

theorem contactShellFiberPieceUnion {m : ℕ} (F : SphereMetric (Fin (m+2)))
    (i : Bool) (U : Set (UnitTangent F)) :
    contactShellChartDomain F i ∩
      (actualContactChartWrite (contactShellChart (m+1) i) ⁻¹' contactUnitNormalizedPreimage F U)=
      contactShellFiberPiece F i false U ∪ contactShellFiberPiece F i true U := by
  ext z
  constructor
  · intro hz
    cases h : contactHemisphereTag (contactRoundDirection z.2)
    · exact Or.inl ⟨hz,h⟩
    · exact Or.inr ⟨hz,h⟩
  · rintro (h|h) <;> exact h.1

theorem actualContactUnitRawDisintegration {m : ℕ} (F : SphereMetric (Fin (m+2)))
    (U : Set (UnitTangent F)) (hU : MeasurableSet U) :
    contactUnitRawMeasure F U=actualContactAngularMass F U*actualContactRadialMass m := by
  rw [contactUnitRawMeasureApply F U hU,contactShellAmbientMeasureApply F _
    (contactUnitNormalizedPreimageMeasurable F U hU)]
  unfold actualContactAngularMass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [contactShellFiberPieceUnion F i U,lintegral_union
    (contactShellFiberPieceMeasurable F i true U hU)
    (contactShellFiberPieceDisjoint F i U)]
  rw [Finset.sum_mul]
  have hJ (j : Bool) :
      (∫⁻ z in contactShellFiberPiece F i j U,
        actualChartSymplecticDensity F (contactShellChart (m+1) i) z)=
      (∫⁻ a in contactShellAngularPiece F i j U,
        contactAngularDensity F (contactShellChart (m+1) i) (contactAngularPole j) a.1 a.2) *
        actualContactRadialMass m := by
    rw [contactShellFiberPieceImage F i j U]
    exact actualContactShellAngularDisintegrationExact F (contactShellChart (m+1) i)
      (contactAngularPole j) (contactAngularPoleSq j) _
      (contactShellAngularPieceMeasurable F i j U hU)
      (by intro a ha;cases i <;> exact mem_univ _) _
      measurableSet_Icc (by intro r hr;linarith [hr.1])
  rw [hJ false,hJ true]
  simp [add_comm]

theorem actualContactRadialMassPositiveFinite (m : ℕ) :
    0<actualContactRadialMass m ∧ actualContactRadialMass m<⊤ := by
  unfold actualContactRadialMass
  have hl : (∫⁻ r in Icc (1:ℝ) 2,(1:ℝ≥0∞))≤
      ∫⁻ r in Icc (1:ℝ) 2,ENNReal.ofReal (r^m) := by
    apply setLIntegral_mono' measurableSet_Icc
    intro r hr
    simpa using ENNReal.ofReal_le_ofReal (one_le_pow₀ (n:=m) hr.1)
  have h1 : (∫⁻ r in Icc (1:ℝ) 2,(1:ℝ≥0∞))=1 := by norm_num [Real.volume_Icc]
  rw [h1] at hl
  refine ⟨zero_lt_one.trans_le hl,?_⟩
  have hB : (∫⁻ r in Icc (1:ℝ) 2,ENNReal.ofReal (r^m))≤
      ∫⁻ r in Icc (1:ℝ) 2,ENNReal.ofReal ((2:ℝ)^m) := by
    apply setLIntegral_mono' measurableSet_Icc
    intro r hr
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith [hr.1]) hr.2 _)
  apply hB.trans_lt
  rw [setLIntegral_const,Real.volume_Icc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem actualContactProbabilityAngularMass {m : ℕ} (hm : 0<m)
    (F : SphereMetric (Fin (m+2))) (U : Set (UnitTangent F)) (hU : MeasurableSet U) :
    actualContactProbability F U=(actualContactAngularMass F univ)⁻¹*actualContactAngularMass F U := by
  have hR := actualContactRadialMassPositiveFinite m
  have hM := contactUnitRawMass (by omega : 1<m+1) F
  rw [actualContactUnitRawDisintegration F univ MeasurableSet.univ] at hM
  have hA₀ : actualContactAngularMass F univ≠0 := by
    intro h
    rw [h,zero_mul] at hM
    exact (lt_irrefl _ hM.1)
  have hAtop : actualContactAngularMass F univ≠⊤ := by
    intro h
    rw [h,ENNReal.top_mul hR.1.ne'] at hM
    exact (lt_irrefl _ hM.2)
  change (contactUnitRawMeasure F univ)⁻¹*contactUnitRawMeasure F U=_
  rw [actualContactUnitRawDisintegration F univ MeasurableSet.univ,
    actualContactUnitRawDisintegration F U hU,ENNReal.mul_inv (Or.inl hA₀) (Or.inl hAtop)]
  rw [mul_mul_mul_comm,ENNReal.inv_mul_cancel hR.1.ne' hR.2.ne,mul_one]

end
end HomogeneousRanders
