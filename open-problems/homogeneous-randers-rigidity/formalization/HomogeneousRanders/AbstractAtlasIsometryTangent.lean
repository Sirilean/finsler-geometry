import HomogeneousRanders.AbstractAtlasIsometry

/-! The actual derivative lift of a smooth atlas isometry respects
the tangent equivalence relation and the norm. The inverse follows
from the real coordinate inverse derivatives. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I) (D : AbstractAtlasIsometry A)

def abstractIsometryLocalState (w : AbstractLocalTangentState A) : AbstractLocalTangentState A :=
  let j := Classical.choose (A.cover (D.base (abstractLocalStateBase A w)))
  let hj := Classical.choose_spec (A.cover (D.base (abstractLocalStateBase A w)))
  ⟨j,(⟨abstractIsometryCoordinateMap A D.base w.1 j w.2.1.val,(A.chart j).map_source hj⟩,
    fderiv ℝ (abstractIsometryCoordinateMap A D.base w.1 j) w.2.1.val w.2.2)⟩

theorem abstractIsometryLocalStateBase (w : AbstractLocalTangentState A) :
    abstractLocalStateBase A (abstractIsometryLocalState A D w)=D.base (abstractLocalStateBase A w) :=
  let _baseHausdorff : T2Space M := inferInstance
  (A.chart _).left_inv (Classical.choose_spec (A.cover (D.base (abstractLocalStateBase A w))))

theorem abstractIsometryLocalStateNorm (w : AbstractLocalTangentState A) :
    abstractLocalStateNorm A (abstractIsometryLocalState A D w)=abstractLocalStateNorm A w :=
  let _baseHausdorff : T2Space M := inferInstance
  D.normPreserving w.1 _ w.2.1.val w.2.2 w.2.1.property
    (Classical.choose_spec (A.cover (D.base (abstractLocalStateBase A w))))

theorem abstractIsometryLocalStateRel (w z : AbstractLocalTangentState A)
    (h : abstractLocalTangentRel A w z) :
    abstractLocalTangentRel A (abstractIsometryLocalState A D w) (abstractIsometryLocalState A D z) := by
  refine ⟨by rw [abstractIsometryLocalStateBase,abstractIsometryLocalStateBase,h.1],?_⟩
  let j := (abstractIsometryLocalState A D w).1
  let k := (abstractIsometryLocalState A D z).1
  have hj : D.base (abstractLocalStateBase A w)∈(A.chart j).source :=
    Classical.choose_spec (A.cover (D.base (abstractLocalStateBase A w)))
  have hk : D.base (abstractLocalStateBase A w)∈(A.chart k).source := by
    rw [h.1]
    exact Classical.choose_spec (A.cover (D.base (abstractLocalStateBase A z)))
  change fderiv ℝ (abstractIsometryCoordinateMap A D.base z.1 k) z.2.1.val z.2.2=
    fderiv ℝ (abstractChartTransition A j k)
      (abstractIsometryCoordinateMap A D.base w.1 j w.2.1.val)
      (fderiv ℝ (abstractIsometryCoordinateMap A D.base w.1 j) w.2.1.val w.2.2)
  rw [h.2,←abstractLocalTangentSameCoordinate A w z h.1,
    abstractIsometryCoordinateSourceComp A D w.1 z.1 k w.2.1.val w.2.1.property
      (abstractLocalStateInChart A w z h.1) hk,
    abstractIsometryCoordinateTargetComp A D w.1 j k w.2.1.val w.2.1.property hj hk]

def abstractAtlasTangentLift : AbstractManifoldTangent A→AbstractManifoldTangent A :=
  Quotient.map (abstractIsometryLocalState A D) (abstractIsometryLocalStateRel A D)

theorem abstractAtlasTangentLiftBase (z : AbstractManifoldTangent A) :
    abstractTangentBase A (abstractAtlasTangentLift A D z)=D.base (abstractTangentBase A z) := by
  obtain ⟨w,rfl⟩ := Quotient.exists_rep z
  exact abstractIsometryLocalStateBase A D w

theorem abstractAtlasTangentLiftNorm (z : AbstractManifoldTangent A) :
    abstractTangentNorm A (abstractAtlasTangentLift A D z)=abstractTangentNorm A z := by
  obtain ⟨w,rfl⟩ := Quotient.exists_rep z
  exact abstractIsometryLocalStateNorm A D w

def abstractAtlasUnitLift : AbstractManifoldUnitState A→AbstractManifoldUnitState A :=
  fun z=>⟨abstractAtlasTangentLift A D z.val,(abstractAtlasTangentLiftNorm A D z.val).trans z.property⟩

theorem abstractAtlasUnitLiftBase (z : AbstractManifoldUnitState A) :
    abstractUnitStateBase A (abstractAtlasUnitLift A D z)=D.base (abstractUnitStateBase A z) :=
  abstractAtlasTangentLiftBase A D z.val

theorem abstractAtlasTangentLiftCoordinate (i j : I) (z : AbstractManifoldTangent A)
    (hi : abstractTangentBase A z∈(A.chart i).source)
    (hj : D.base (abstractTangentBase A z)∈(A.chart j).source) :
    abstractTangentCoordinateVelocity A j (abstractAtlasTangentLift A D z)=
      fderiv ℝ (abstractIsometryCoordinateMap A D.base i j) (A.chart i (abstractTangentBase A z))
        (abstractTangentCoordinateVelocity A i z) := by
  obtain ⟨w,rfl⟩ := Quotient.exists_rep z
  let w' := abstractIsometryLocalState A D w
  let k := w'.1
  have hk : D.base (abstractLocalStateBase A w)∈(A.chart k).source :=
    Classical.choose_spec (A.cover (D.base (abstractLocalStateBase A w)))
  have hj' : abstractLocalStateBase A w'∈(A.chart j).source := by
    rw [abstractIsometryLocalStateBase];exact hj
  change abstractTangentCoordinateVelocity A j (abstractTangentChartMap A k w'.2)=_
  rw [abstractTangentCoordinateVelocityMk A j k w'.2 hj']
  change fderiv ℝ (abstractChartTransition A k j)
      (abstractIsometryCoordinateMap A D.base w.1 k w.2.1.val)
      (fderiv ℝ (abstractIsometryCoordinateMap A D.base w.1 k) w.2.1.val w.2.2)=_
  rw [abstractIsometryCoordinateTargetComp A D w.1 k j w.2.1.val w.2.1.property hk hj]
  change _=fderiv ℝ (abstractIsometryCoordinateMap A D.base i j)
    (abstractChartTransition A w.1 i w.2.1.val)
      (abstractTangentCoordinateVelocity A i (abstractTangentChartMap A w.1 w.2))
  rw [abstractTangentCoordinateVelocityMk A i w.1 w.2 hi]
  exact (abstractIsometryCoordinateSourceComp A D w.1 i j w.2.1.val w.2.1.property hi hj w.2.2).symm

def abstractAtlasIsometryInverse : AbstractAtlasIsometry A where
  base := D.base.symm
  smoothF := D.smoothInv
  smoothInv := by simpa using D.smoothF
  normPreserving := by
    intro i j q w hq hj
    let a := abstractIsometryCoordinateMap A D.base.symm i j
    let b := abstractIsometryCoordinateMap A D.base j i
    have hqa : a q∈(A.chart j).target := (A.chart j).map_source hj
    have hbi : D.base ((A.chart j).symm (a q))∈(A.chart i).source := by
      change D.base ((A.chart j).symm (A.chart j (D.base.symm ((A.chart i).symm q))))∈_
      rw [(A.chart j).left_inv hj,D.base.apply_symm_apply]
      exact (A.chart i).map_target hq
    have he : b (a q)=q := by
      unfold a b abstractIsometryCoordinateMap
      change A.chart i (D.base ((A.chart j).symm (A.chart j (D.base.symm ((A.chart i).symm q)))))=q
      rw [(A.chart j).left_inv hj,D.base.apply_symm_apply,(A.chart i).right_inv hq]
    have hc := abstractIsometryCoordinateInverseDerivative A D j i (a q) hqa hbi
      (fderiv ℝ a q w)
    change fderiv ℝ a (b (a q)) (fderiv ℝ b (a q) (fderiv ℝ a q w))=fderiv ℝ a q w at hc
    rw [he] at hc
    have hsur : Surjective (fderiv ℝ b (a q)) :=
      (LinearMap.injective_iff_surjective).mp (abstractIsometryCoordinateDerivativeInjective A D j i (a q) hqa hbi)
    obtain ⟨v,hv⟩ := hsur w
    have hleft := abstractIsometryCoordinateInverseDerivative A D j i (a q) hqa hbi v
    change fderiv ℝ a (b (a q)) (fderiv ℝ b (a q) v)=v at hleft
    rw [he,hv] at hleft
    have hInv : fderiv ℝ b (a q) (fderiv ℝ a q w)=w := by rw [hleft,hv]
    have hh := D.normPreserving j i (a q) (fderiv ℝ a q w) hqa hbi
    change A.norm i (b (a q)) (fderiv ℝ b (a q) (fderiv ℝ a q w)) = _ at hh
    rw [he,hInv] at hh
    exact hh.symm

end
end HomogeneousRanders
