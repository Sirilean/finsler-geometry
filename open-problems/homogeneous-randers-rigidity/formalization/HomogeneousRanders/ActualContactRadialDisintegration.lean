import HomogeneousRanders.ActualContactRadialChartMeasure
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-! Tonelli in the original normalized angular coordinates. The measure
preserving coordinate rearrangement separates the first fibre coordinate
without an additional Jacobian. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal

abbrev ContactAngularCoordinates (m : ℕ) := Vec (Fin (m+1)) × Vec (Fin m)

def contactRadiusProductEquiv (m : ℕ) :
    ContactAngularCoordinates m × ℝ ≃ᵐ ChartPhase (m+1) :=
  (MeasurableEquiv.prodAssoc :
    (Vec (Fin (m+1)) × Vec (Fin m)) × ℝ ≃ᵐ
      Vec (Fin (m+1)) × (Vec (Fin m) × ℝ)).trans
    ((MeasurableEquiv.refl _).prodCongr
      ((MeasurableEquiv.prodComm : Vec (Fin m) × ℝ ≃ᵐ ℝ × Vec (Fin m)).trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1)=>ℝ) 0).symm))

theorem contactRadiusProductEquivApply (m : ℕ) (z : ContactAngularCoordinates m × ℝ) :
    contactRadiusProductEquiv m z=(z.1.1,Fin.cons z.2 z.1.2) := by
  apply Prod.ext
  · rfl
  · change Fin.insertNth (0 : Fin (m+1)) (α := fun _ => ℝ) z.2 z.1.2 = _
    simp

theorem contactRadiusProductEquivVolume (m : ℕ) :
    MeasurePreserving (contactRadiusProductEquiv m) := by
  have hA : MeasurePreserving
      (MeasurableEquiv.prodAssoc :
        (Vec (Fin (m+1)) × Vec (Fin m)) × ℝ ≃ᵐ
          Vec (Fin (m+1)) × (Vec (Fin m) × ℝ)) :=
    volume_preserving_prodAssoc
  have hS : MeasurePreserving
      (MeasurableEquiv.prodComm : Vec (Fin m) × ℝ ≃ᵐ ℝ × Vec (Fin m)) :=
    Measure.measurePreserving_swap
  have hF := MeasurePreserving.symm
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1)=>ℝ) 0)
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m+1)=>ℝ) 0)
  have hI : MeasurePreserving (id : Vec (Fin (m+1))→Vec (Fin (m+1))) :=
    MeasurePreserving.id _
  exact (hI.prod (hF.comp hS)).comp hA

theorem actualContactShellAngularDisintegration {ι : Type*} [Fintype ι] {m : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι (m+1)) (s : ℝ) (hs : s*s=1)
    (A : Set (ContactAngularCoordinates m)) (hA : MeasurableSet A)
    (hQ : ∀ a∈A,a.1∈C.U)
    (I : Set ℝ) (hI : MeasurableSet I) (hR : ∀ r∈I,0<r)
    (hD : AEMeasurable (fun a : ContactAngularCoordinates m=>contactAngularDensity F C s a.1 a.2)
      ((volume : Measure (ContactAngularCoordinates m)).restrict A)) :
    (∫⁻ z in contactRadialCoordinateMap F C s '' (contactRadiusProductEquiv m '' (A ×ˢ I)),
      actualChartSymplecticDensity F C z)=
      (∫⁻ a in A,contactAngularDensity F C s a.1 a.2) *
        ∫⁻ r in I,ENNReal.ofReal (r^m) := by
  let E := contactRadiusProductEquiv m
  let U := E '' (A ×ˢ I)
  have hU : MeasurableSet U := E.measurableEmbedding.measurableSet_image' (hA.prod hI)
  have hS : ∀ z∈U,z.1∈C.U ∧ 0<z.2 0 := by
    rintro z ⟨a,ha,rfl⟩
    rw [contactRadiusProductEquivApply]
    exact ⟨hQ _ ha.1,by simpa using hR _ ha.2⟩
  rw [actualContactRadialChartMeasure F C s hs U hU hS]
  rw [←(contactRadiusProductEquivVolume m).setLIntegral_comp_emb E.measurableEmbedding
    (fun z=>ENNReal.ofReal ((z.2 0)^m)*contactAngularDensity F C s z.1
      (fun i=>z.2 i.succ)) (A ×ˢ I)]
  have hf : (fun z : ContactAngularCoordinates m × ℝ=>
      ENNReal.ofReal (((E z).2 0)^m)*contactAngularDensity F C s (E z).1
        (fun i=>(E z).2 i.succ))=
      (fun z=>contactAngularDensity F C s z.1.1 z.1.2 * ENNReal.ofReal (z.2^m)) := by
    funext z
    rw [contactRadiusProductEquivApply]
    simp [mul_comm]
  rw [hf,Measure.volume_eq_prod,←Measure.prod_restrict]
  exact lintegral_prod_mul hD (show AEMeasurable (fun r : ℝ => ENNReal.ofReal (r^m)) (volume.restrict I) by fun_prop)

end
end HomogeneousRanders
