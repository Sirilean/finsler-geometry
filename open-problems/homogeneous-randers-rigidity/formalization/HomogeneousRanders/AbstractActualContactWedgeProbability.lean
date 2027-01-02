import HomogeneousRanders.AbstractActualContactAngularPartition
import HomogeneousRanders.ActualContactWedgeProbability

/-! The normalized shell probability is literally the original
Hilbert contact volume α∧(dα)^m, normalized by its actual total
mass. The arbitrary-atlas angular determinant computes the
true wedge coefficient; radial measure cancels from the ratio. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal BigOperators
universe u v
variable {m : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas (m+1) M I)
local notation "S" => AbstractContactRadialState A
local notation "U" => AbstractManifoldUnitState A
local instance : MeasurableSpace S := borel S
local instance : BorelSpace S := ⟨rfl⟩
local instance : MeasurableSpace U := borel U
local instance : BorelSpace U := ⟨rfl⟩
variable (C : AbstractContactFiniteCharts A) (fallback : AbstractManifoldUnitState A)

theorem abstractContactRadialJacobianContinuousAt (i : I) (s : ℝ) (hs : s*s=1)
    (z : ChartPhase (m+1)) (hz : z.1∈(A.chart i).target) :
    ContinuousAt (fun z=>(fderiv ℝ (abstractContactRadialCoordinateMap A i s) z).det) z := by
  have h : ContDiffAt ℝ 1 (fderiv ℝ (abstractContactRadialCoordinateMap A i s)) z :=
    (abstractContactRadialCoordinateMapSmooth A i s hs z hz).fderiv_right
      (WithTop.coe_le_coe.mpr (le_top : ((1:ℕ∞)+1) ≤ ⊤))
  have hdet : Continuous (fun D : ChartPhase (m+1)→L[ℝ]ChartPhase (m+1)=>D.det) :=
    ContinuousLinearMap.continuous_det
  exact ContinuousAt.comp (g:=fun D : ChartPhase (m+1)→L[ℝ]ChartPhase (m+1)=>D.det)
    (f:=fderiv ℝ (abstractContactRadialCoordinateMap A i s)) hdet.continuousAt h.continuousAt

theorem abstractContactAngularDensityContinuousOn (i : I) (s : ℝ) (hs : s*s=1) :
    ContinuousOn (fun a : ContactAngularCoordinates m=>abstractContactAngularDensity A i s a.1 a.2)
      {a | a.1∈(A.chart i).target} := by
  intro a ha
  let Z : ContactAngularCoordinates m→ChartPhase (m+1) := fun a=>(a.1,Fin.cons 1 a.2)
  let B := abstractContactRadialCoordinateMap A i s
  have hZ : ContinuousAt Z a := by
    apply continuousAt_fst.prodMk
    apply continuousAt_pi.mpr
    intro j
    refine Fin.cases ?_ (fun k=>?_) j
    · exact continuousAt_const
    · exact (continuous_apply k).continuousAt.comp continuousAt_snd
  have han := abstractContactAngularUnitNonzero A i s hs a ha
  have hb : B (Z a)=(a.1,abstractContactAngularUnit A i s a.1 a.2) := by
    simp [B,Z,abstractContactRadialCoordinateMap]
  let d := fun b : ContactAngularCoordinates m=>|(fderiv ℝ B (Z b)).det|
  let g := fun z : ChartPhase (m+1)=>|(gMatrix (abstractAtlasEnergy A i) z.1 z.2).det|
  have hD : ContinuousAt d a := by
    have h := (abstractContactRadialJacobianContinuousAt A i s hs (Z a) ha).comp hZ
    exact h.abs
  have hV : ContinuousAt (B ∘ Z) a :=
    (abstractContactRadialCoordinateMapSmooth A i s hs (Z a) ha).continuousAt.comp hZ
  have hG : ContinuousAt g (B (Z a)) := by
    rw [hb]
    exact abstractContactChartDensityContinuous A i _ ⟨ha,han⟩
  have hGComp : ContinuousAt (fun b : ContactAngularCoordinates m=>g (B (Z b))) a :=
    ContinuousAt.comp (g:=g) (f:=B ∘ Z) hG hV
  have hProd : ContinuousAt (fun b : ContactAngularCoordinates m=>d b*g (B (Z b))) a := hD.mul hGComp
  have hOf : ContinuousAt (fun b : ContactAngularCoordinates m=>ENNReal.ofReal (d b*g (B (Z b)))) a :=
    ContinuousAt.comp (g:=ENNReal.ofReal) (f:=fun b=>d b*g (B (Z b)))
      ENNReal.continuous_ofReal.continuousAt hProd
  have he : (fun b : ContactAngularCoordinates m=>abstractContactAngularDensity A i s b.1 b.2)=
      (fun b=>ENNReal.ofReal (d b*g (B (Z b)))) := by
    funext b
    change ENNReal.ofReal (d b)*ENNReal.ofReal (g (B (Z b)))=_
    rw [ENNReal.ofReal_mul (abs_nonneg _)]
  rw [he]
  exact hOf.continuousWithinAt

theorem abstractContactAngularDensityAEMeasurable (i : I) (s : ℝ) (hs : s*s=1)
    (V : Set (ContactAngularCoordinates m)) (hV : MeasurableSet V)
    (hQ : ∀ a∈V,a.1∈(A.chart i).target) :
    AEMeasurable (fun a : ContactAngularCoordinates m=>abstractContactAngularDensity A i s a.1 a.2)
      ((volume : Measure (ContactAngularCoordinates m)).restrict V) := by
  classical
  let f := fun a : ContactAngularCoordinates m=>abstractContactAngularDensity A i s a.1 a.2
  let g := V.piecewise f (fun _=>0)
  have hC : ContinuousOn f V := (abstractContactAngularDensityContinuousOn A i s hs).mono hQ
  have hg : Measurable g := hC.measurable_piecewise continuous_const.continuousOn hV
  refine hg.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem hV] with a ha
  exact Set.piecewise_eq_of_mem _ _ _ ha

def abstractActualContactAngularMass (V : Set U) : ℝ≥0∞ :=
  ∑ k : Fin C.count,∑ j : Bool,∫⁻ a in abstractContactAngularPiece A C fallback k j V,
    abstractContactAngularDensity A (C.index k) (contactAngularPole j) a.1 a.2

theorem abstractActualContactUnitRawDisintegration (V : Set U) (hV : MeasurableSet V) :
    abstractContactUnitRawMeasure A C fallback V=
      abstractActualContactAngularMass A C fallback V*actualContactRadialMass m := by
  rw [abstractContactUnitRawMeasureApply A C fallback V hV,
    abstractActualContactShellMeasureApply A C fallback _ ((show Continuous (Prod.fst : S→U) from continuous_fst).measurable hV)]
  unfold abstractActualContactAngularMass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  let P := abstractContactShellChartDomain A C fallback k∩
    (abstractContactSlitChartWrite A (C.index k) fallback ⁻¹' (Prod.fst ⁻¹' V))
  let X := fun j : Bool=>abstractContactShellFiberPiece A C fallback k j V
  have hUnion : P=X false∪X true := by
    ext z;constructor
    · intro hz
      cases h : contactHemisphereTag (contactRoundDirection z.2)
      · exact Or.inl ⟨hz,h⟩
      · exact Or.inr ⟨hz,h⟩
    · rintro (h|h)<;>exact h.1
  have hDis : Disjoint (X false) (X true) := Set.disjoint_left.mpr (fun z h₀ h₁=>by
    have he := h₀.2.symm.trans h₁.2
    contradiction)
  change (∫⁻ z in P,abstractChartContactDensity A (C.index k) z)=_
  rw [hUnion,lintegral_union (abstractContactShellFiberPieceMeasurable A C fallback k true V hV) hDis]
  rw [Finset.sum_mul]
  have hJ (j : Bool) :
      (∫⁻ z in X j,abstractChartContactDensity A (C.index k) z)=
        (∫⁻ a in abstractContactAngularPiece A C fallback k j V,
          abstractContactAngularDensity A (C.index k) (contactAngularPole j) a.1 a.2)*actualContactRadialMass m := by
    rw [show X j=abstractContactShellFiberPiece A C fallback k j V from rfl,
      abstractContactShellFiberPieceImage A C fallback k j V]
    have hMeas := abstractContactAngularPieceMeasurable A C fallback k j V hV
    have hQ : ∀ a∈abstractContactAngularPiece A C fallback k j V,a.1∈(A.chart (C.index k)).target := fun a ha=>ha.1
    exact abstractActualContactShellAngularDisintegration A (C.index k) (contactAngularPole j)
      (contactAngularPoleSq j) _ hMeas hQ _ measurableSet_Icc
      (fun r hr=>by linarith [hr.1])
      (abstractContactAngularDensityAEMeasurable A (C.index k) (contactAngularPole j) (contactAngularPoleSq j) _ hMeas hQ)
  rw [hJ false,hJ true]
  simp
  exact add_comm _ _

def abstractActualContactWedgeMass (V : Set U) : ℝ≥0∞ :=
  ∑ k : Fin C.count,∑ j : Bool,∫⁻ a in abstractContactAngularPiece A C fallback k j V,
    let i := C.index k
    let s := contactAngularPole j
    let D := fderiv ℝ (abstractContactRadialCoordinateMap A i s) (a.1,Fin.cons 1 a.2)
    let v := abstractContactAngularUnit A i s a.1 a.2
    ENNReal.ofReal |(m.factorial:ℝ)*(D.det*(gMatrix (abstractAtlasEnergy A i) a.1 v).det)|

theorem abstractActualContactWedgeMassFactor (V : Set U) (hV : MeasurableSet V) :
    abstractActualContactWedgeMass A C fallback V=
      (m.factorial:ℝ≥0∞)*abstractActualContactAngularMass A C fallback V := by
  unfold abstractActualContactWedgeMass abstractActualContactAngularMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hMeas := abstractContactAngularPieceMeasurable A C fallback k j V hV
  have hQ : ∀ a∈abstractContactAngularPiece A C fallback k j V,a.1∈(A.chart (C.index k)).target := fun a ha=>ha.1
  have hD := abstractContactAngularDensityAEMeasurable A (C.index k) (contactAngularPole j) (contactAngularPoleSq j) _ hMeas hQ
  rw [←lintegral_const_mul'' _ hD]
  apply setLIntegral_congr_fun hMeas
  intro a ha
  let i := C.index k
  let s := contactAngularPole j
  let v := abstractContactAngularUnit A i s a.1 a.2
  have hB : abstractContactRadialCoordinateMap A i s (a.1,Fin.cons 1 a.2)=(a.1,v) := by
    simp [abstractContactRadialCoordinateMap,v]
  unfold abstractContactAngularDensity abstractChartContactDensity
  dsimp only
  rw [hB,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_mul (abs_nonneg _),ENNReal.ofReal_natCast]

theorem abstractActualContactProbIsNormalizedWedge (V : Set U) (hV : MeasurableSet V) :
    abstractActualContactProbability A C fallback V=
      (abstractActualContactWedgeMass A C fallback univ)⁻¹*abstractActualContactWedgeMass A C fallback V := by
  have hR := actualContactRadialMassPositiveFinite m
  have hM := abstractContactUnitRawMass A C fallback (by omega : 1≤m+1)
  rw [abstractActualContactUnitRawDisintegration A C fallback univ MeasurableSet.univ] at hM
  have hA₀ : abstractActualContactAngularMass A C fallback univ≠0 := by
    intro h;rw [h,zero_mul] at hM;exact (lt_irrefl _ hM.1)
  have hATop : abstractActualContactAngularMass A C fallback univ≠⊤ := by
    intro h;rw [h,ENNReal.top_mul hR.1.ne'] at hM;exact (lt_irrefl _ hM.2)
  have hfac₀ : (m.factorial:ℝ≥0∞)≠0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hfacTop : (m.factorial:ℝ≥0∞)≠⊤ := ENNReal.natCast_ne_top _
  change (abstractContactUnitRawMeasure A C fallback univ)⁻¹*abstractContactUnitRawMeasure A C fallback V=_
  rw [abstractActualContactUnitRawDisintegration A C fallback univ MeasurableSet.univ,
    abstractActualContactUnitRawDisintegration A C fallback V hV,
    ENNReal.mul_inv (Or.inl hA₀) (Or.inl hATop)]
  rw [mul_mul_mul_comm,ENNReal.inv_mul_cancel hR.1.ne' hR.2.ne,mul_one,
    abstractActualContactWedgeMassFactor A C fallback univ MeasurableSet.univ,
    abstractActualContactWedgeMassFactor A C fallback V hV,ENNReal.mul_inv (Or.inl hfac₀) (Or.inl hfacTop),
    mul_mul_mul_comm,ENNReal.inv_mul_cancel hfac₀ hfacTop,one_mul]

end
end HomogeneousRanders
