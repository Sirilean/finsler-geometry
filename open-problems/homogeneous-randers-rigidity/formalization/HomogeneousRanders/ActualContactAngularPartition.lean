import HomogeneousRanders.ActualContactAngularDensityMeasurable
import HomogeneousRanders.ActualContactProbability

/-! The angular partition is selected from the original chart fibre.
Both positive radial rescaling and the actual F-unit normalization
preserve its hemisphere label. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Topology Filter
open scoped ContDiff ENNReal

def contactAngularPole (j : Bool) : ℝ := if j then -1 else 1

theorem contactAngularPoleSq (j : Bool) :
    contactAngularPole j*contactAngularPole j=1 := by
  cases j <;> norm_num [contactAngularPole]

theorem contactAngularPoleDomain {m : ℕ} (w : Vec (Fin (m+1))) (hw : OnSphere w) :
    w∈actualStereoDomain (contactAngularPole (contactHemisphereTag w)) := by
  refine (show w ∈ {x | OnSphere x} ∩ actualStereoDomain (contactAngularPole (contactHemisphereTag w)) from ⟨hw, ?_⟩).2
  by_cases h : 0<w 0
  · have htag : contactHemisphereTag w=true := by simp [contactHemisphereTag,h]
    rw [htag]
    change (-1:ℝ)*w 0≠1
    linarith
  · have htag : contactHemisphereTag w=false := by simp [contactHemisphereTag,h]
    rw [htag]
    change (1:ℝ)*w 0≠1
    linarith

theorem contactAngularUnitChartWrite {ι : Type*} [Fintype ι] {m : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι (m+1)) (s : ℝ) (hs : s*s=1)
    (a : ContactAngularCoordinates m) (hq : a.1∈C.U) :
    actualContactChartWrite C (a.1,contactAngularUnit F C s a.1 a.2)∈
      finslerUnitTangentLocus F :=
  ⟨C.sphereImage _ hq,C.tangentImage _ hq _,contactAngularUnitNorm F C s hs _ _ hq⟩

theorem contactAngularChartRadialReadout {ι : Type*} [Fintype ι] {m : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι (m+1)) (s : ℝ) (hs : s*s=1)
    (a : ContactAngularCoordinates m) (hq : a.1∈C.U) (r : ℝ) (hr : 0<r) :
    let y := actualContactChartWrite C (contactRadialCoordinateMap F C s
      (contactRadiusProductEquiv m (a,r)))
    let x := actualContactChartWrite C (a.1,contactAngularUnit F C s a.1 a.2)
    actualContactRadius F y=r ∧ actualContactUnitNormalize F y=x ∧
      contactRoundDirection ((contactRadialCoordinateMap F C s
        (contactRadiusProductEquiv m (a,r))).2)=actualStereoX s a.2 := by
  let u := contactAngularUnit F C s a.1 a.2
  have hu := contactAngularUnitNorm F C s hs a.1 a.2 hq
  have hun : u≠0 := by
    intro h
    change contactChartRadius F C a.1 u=1 at hu
    rw [h] at hu
    simp [contactChartRadius,F.zero _ (C.sphereImage _ hq)] at hu
  rw [contactRadiusProductEquivApply]
  change actualContactRadius F (actualContactChartWrite C (a.1,r • u))=r ∧
    actualContactUnitNormalize F (actualContactChartWrite C (a.1,r • u))=
      actualContactChartWrite C (a.1,u) ∧ contactRoundDirection (r • u)=actualStereoX s a.2
  have hW : actualContactChartWrite C (a.1,r • u)=
      actualContactRadialExpand r (actualContactChartWrite C (a.1,u)) := by
    simp [actualContactChartWrite,actualContactRadialExpand,map_smul]
  refine ⟨?_,?_,?_⟩
  · change contactChartRadius F C a.1 (r • u)=r
    rw [contactChartRadiusScale F C a.1 u hq r hr,hu,mul_one]
  · rw [hW]
    exact actualContactNormalizeRadialExpand F _ (contactAngularUnitChartWrite F C s hs a hq) r hr
  · rw [contactRoundDirectionScale u hun r hr]
    exact contactAngularRoundDirection F C s hs a.1 a.2 hq

def contactShellAngularPiece {m : ℕ} (F : SphereMetric (Fin (m+2)))
    (i j : Bool) (U : Set (UnitTangent F)) : Set (ContactAngularCoordinates m) :=
  {a | contactHemisphereTag (actualStereoX (contactAngularPole j) a.2)=j ∧
    let C := contactShellChart (m+1) i
    let x := actualContactChartWrite C (a.1,contactAngularUnit F C (contactAngularPole j) a.1 a.2)
    contactHemisphereTag x.1=i ∧ x∈contactUnitNormalizedPreimage F U}

theorem contactShellAngularPieceMeasurable {m : ℕ} (F : SphereMetric (Fin (m+2)))
    (i j : Bool) (U : Set (UnitTangent F)) (hU : MeasurableSet U) :
    MeasurableSet (contactShellAngularPiece F i j U) := by
  let C := contactShellChart (m+1) i
  let s := contactAngularPole j
  let x := fun a : ContactAngularCoordinates m=>
    actualContactChartWrite C (a.1,contactAngularUnit F C s a.1 a.2)
  have hX : Continuous x := by
    apply continuous_iff_continuousAt.mpr
    intro a
    have hq : a.1∈C.U := by cases i <;> exact mem_univ _
    have hB := (contactAngularUnitSmooth F C s (contactAngularPoleSq j) a.1 a.2 hq).continuousAt
    exact (contactShellChartWriteContinuous i).continuousAt.comp (continuousAt_fst.prodMk hB)
  have h1 : MeasurableSet {a : ContactAngularCoordinates m | contactHemisphereTag (actualStereoX s a.2) = j} := (measurableSet_singleton j).preimage
    (contactHemisphereTagMeasurable.comp ((actualStereoXSmooth s).continuous.measurable.comp measurable_snd))
  have h2 := (measurableSet_singleton i).preimage
    (contactHemisphereTagMeasurable.comp (measurable_fst.comp hX.measurable))
  have h3 := (contactUnitNormalizedPreimageMeasurable F U hU).preimage hX.measurable
  exact h1.inter (h2.inter h3)

end
end HomogeneousRanders
