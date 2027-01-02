import HomogeneousRanders.AbstractTangentChartOpen

/-! The genuine canonical geodesic in the abstract tangent bundle:
the position and velocity are actual chart coordinates of a
single quotient tangent state. Every chart meeting the state
uses the same geometrically transformed velocity. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Topology Filter
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)

def abstractTangentRepresentative (z : AbstractManifoldTangent A) : AbstractLocalTangentState A :=
  Classical.choose (Quotient.exists_rep z)

theorem abstractTangentRepresentativeEq (z : AbstractManifoldTangent A) :
    Quotient.mk (abstractTangentSetoid A) (abstractTangentRepresentative A z)=z :=
  Classical.choose_spec (Quotient.exists_rep z)

def abstractTangentCoordinateVelocity (i : I) (z : AbstractManifoldTangent A) :
    Vec (Fin n) :=
  let w := abstractTangentRepresentative A z
  fderiv ℝ (abstractChartTransition A w.1 i) w.2.1.val w.2.2

theorem abstractTangentCoordinateVelocityMk (i j : I)
    (w : AbstractTangentChartDomain A j)
    (hi : (A.chart j).symm w.1.val∈(A.chart i).source) :
    abstractTangentCoordinateVelocity A i (abstractTangentChartMap A j w)=
      fderiv ℝ (abstractChartTransition A j i) w.1.val w.2 := by
  let z := abstractTangentChartMap A j w
  let r := abstractTangentRepresentative A z
  have h : abstractLocalTangentRel A r ⟨j,w⟩ :=
    Quotient.exact (abstractTangentRepresentativeEq A z)
  have hrj := abstractLocalStateInChart A r ⟨j,w⟩ h.1
  have hri : abstractLocalStateBase A r∈(A.chart i).source := h.1.symm ▸ hi
  change fderiv ℝ (abstractChartTransition A r.1 i) r.2.1.val r.2.2=_
  rw [h.2,←abstractLocalTangentSameCoordinate A r ⟨j,w⟩ h.1]
  exact (abstractChartTransitionDerivativeComp A r.1 j i r.2.1.val r.2.1.property hrj hri r.2.2).symm

theorem abstractTangentCoordinateVelocitySame (i : I)
    (w : AbstractTangentChartDomain A i) :
    abstractTangentCoordinateVelocity A i (abstractTangentChartMap A i w)=w.2 := by
  rw [abstractTangentCoordinateVelocityMk A i i w ((A.chart i).map_target w.1.property),
    abstractChartTransitionSelfDerivative A i w.1.val w.1.property]
  rfl

def abstractStatePosition (i : I) (z : AbstractManifoldUnitState A) : Vec (Fin n) :=
  A.chart i (abstractUnitStateBase A z)

def abstractStateVelocity (i : I) (z : AbstractManifoldUnitState A) : Vec (Fin n) :=
  abstractTangentCoordinateVelocity A i z.val

/-- The ordinary autonomous chart ODE in every chart that meets
the current state. Position and velocity functions are defined
from the actual tangent quotient, not a chosen flow field. -/
def AbstractAtlasGeodesicAt (c : ℝ→AbstractManifoldUnitState A) (t : ℝ) : Prop :=
  ContinuousAt c t ∧
  ∀ i,abstractUnitStateBase A (c t)∈(A.chart i).source →
    HasDerivAt (fun r=>abstractStatePosition A i (c r)) (abstractStateVelocity A i (c t)) t ∧
    HasDerivAt (fun r=>abstractStateVelocity A i (c r))
      ((-2:ℝ) • spray (abstractAtlasEnergy A i)
        (abstractStatePosition A i (c t)) (abstractStateVelocity A i (c t))) t

def AbstractAtlasGeo (d : ℝ) (c : ℝ→AbstractManifoldUnitState A) : Prop :=
  ∀ t∈Ioo (-d) d,AbstractAtlasGeodesicAt A c t

theorem abstractAtlasGeoRestrict (d e : ℝ) (c : ℝ→AbstractManifoldUnitState A)
    (he : 0<e) (hed : e≤d) (hc : AbstractAtlasGeo A d c) :
    AbstractAtlasGeo A e c :=
  have _positive : 0 < d := he.trans_le hed
  fun t ht=>hc t ⟨(neg_le_neg hed).trans_lt ht.1,ht.2.trans_le hed⟩

theorem abstractAtlasGeoCongr (d : ℝ) (c e : ℝ→AbstractManifoldUnitState A)
    (h : EqOn c e (Ioo (-d) d)) (hc : AbstractAtlasGeo A d c) :
    AbstractAtlasGeo A d e := by
  intro t ht
  have hnear : c=ᶠ[nhds t]e := by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr;exact h hr
  have he := h ht
  obtain ⟨hcont,hd⟩ := hc t ht
  refine ⟨hcont.congr hnear,?_⟩
  intro i hi
  obtain ⟨h1,h2⟩ := hd i (by rwa [he])
  rw [he] at h1 h2
  exact ⟨h1.congr_of_eventuallyEq (hnear.symm.fun_comp (abstractStatePosition A i)),
    h2.congr_of_eventuallyEq (hnear.symm.fun_comp (abstractStateVelocity A i))⟩

end
end HomogeneousRanders
