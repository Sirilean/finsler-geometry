import HomogeneousRanders.AbstractCoverPullbackState

/-! Complete real-time orbits lift through a genuine covering by
actual path transport on the simply connected parameter line.
Uniqueness of these real-parameter lifts yields the full lifted
group law and deck commutation. Pullback state completeness is
therefore not a premise of the universal-cover argument. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Topology
open scoped ContinuousMap

theorem actualRealLocalPathBasis : ActualLocalPathBasis ℝ := by
  intro U hU x hx
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  refine ⟨Metric.ball x r,Metric.isOpen_ball,Metric.mem_ball_self hr,hsub,?_⟩
  intro y hy
  let J := ((convex_ball x r).isPathConnected ⟨x,Metric.mem_ball_self hr⟩).joinedIn
    x (Metric.mem_ball_self hr) y hy
  exact ⟨J.somePath,fun t=>hsub (J.somePath_mem t)⟩

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
  {p : E→X} (hp : IsCoveringMap p)
  {Geo : ℝ→(ℝ→X)→Prop} (G : AbstractActualCompleteFlow Geo)
  (hcont : ∀ x,Continuous (fun t=>G.flow t x))

def abstractCompleteCoverFlow (t : ℝ) (x : E) : E :=
  actualBasedCoverLift hp ⟨fun s=>G.flow s (p x),hcont (p x)⟩ 0
    ⟨x,mem_singleton_iff.mpr (G.initial (p x)).symm⟩ t

theorem abstractCompleteCoverFlowOver (t : ℝ) (x : E) :
    p (abstractCompleteCoverFlow hp G hcont t x)=G.flow t (p x) :=
  actualBasedCoverLiftOver _ _ _ _ t

theorem abstractCompleteCoverFlowContinuous (x : E) :
    Continuous (fun t=>abstractCompleteCoverFlow hp G hcont t x) :=
  actualBasedCoverLiftContinuous _ _ _ _ actualRealLocalPathBasis

theorem abstractCompleteCoverFlowInitial (x : E) :
    abstractCompleteCoverFlow hp G hcont 0 x=x :=
  actualBasedCoverLiftAtBase _ _ _ _

theorem abstractCompleteCoverFlowAdd (s t : ℝ) (x : E) :
    abstractCompleteCoverFlow hp G hcont (s+t) x=
      abstractCompleteCoverFlow hp G hcont s (abstractCompleteCoverFlow hp G hcont t x) := by
  let L := abstractCompleteCoverFlow hp G hcont
  have h := actualCoverLiftUnique hp
    ((abstractCompleteCoverFlowContinuous hp G hcont x).comp
      (continuous_id.add continuous_const))
    (abstractCompleteCoverFlowContinuous hp G hcont (L t x))
    (fun r=>by
      change p (L (r+t) x)=p (L r (L t x))
      unfold L
      rw [abstractCompleteCoverFlowOver hp G hcont,abstractCompleteCoverFlowOver hp G hcont,
        abstractCompleteCoverFlowOver hp G hcont,G.groupLaw])
    (0:ℝ) (by simp only [comp_apply,id_eq]; rw [zero_add,abstractCompleteCoverFlowInitial])
  exact congrFun h s

theorem abstractCompleteCoverFlowCommutes (D : ActualDeck p) (t : ℝ) (x : E) :
    abstractCompleteCoverFlow hp G hcont t (D.val x)=
      D.val (abstractCompleteCoverFlow hp G hcont t x) := by
  let L := abstractCompleteCoverFlow hp G hcont
  have h := actualCoverLiftUnique hp
    (abstractCompleteCoverFlowContinuous hp G hcont (D.val x))
    (D.val.continuous.comp (abstractCompleteCoverFlowContinuous hp G hcont x))
    (fun s=>by
      change p (L s (D.val x))=p (D.val (L s x))
      unfold L
      rw [D.property,abstractCompleteCoverFlowOver hp G hcont,abstractCompleteCoverFlowOver hp G hcont,D.property])
    (0:ℝ) (by simp only [comp_apply]; rw [abstractCompleteCoverFlowInitial,abstractCompleteCoverFlowInitial])
  exact congrFun h t

/-- Precisely the local equation on the pulled-back state chart:
the curve is continuous and its projection is an actual local
state solution in the base. Under the actual local isometric
chart identification this is the lifted geodesic equation. -/
def abstractPulledBackGeo (d : ℝ) (c : ℝ→E) : Prop :=
  ContinuousOn c (Ioo (-d) d) ∧ Geo d (p ∘ c)

include hp G hcont in
theorem abstractCompleteCoverFlowActual :
    Nonempty (AbstractActualCompleteFlow (abstractPulledBackGeo (p:=p) (Geo:=Geo))) := by
  let L := abstractCompleteCoverFlow hp G hcont
  refine ⟨⟨L,abstractCompleteCoverFlowInitial hp G hcont,
    abstractCompleteCoverFlowAdd hp G hcont,G.radius,G.positive,?_⟩⟩
  intro t x
  constructor
  · exact ((abstractCompleteCoverFlowContinuous hp G hcont x).comp
      (continuous_const.add continuous_id)).continuousOn
  · have he : p ∘ (fun s=>L (t+s) x)=(fun s=>G.flow (t+s) (p x)) :=
      funext (fun s=>abstractCompleteCoverFlowOver hp G hcont (t+s) x)
    rw [he]
    exact G.actualAtEveryTime t (p x)

include G hcont in
theorem abstractCompletePullbackStateFlow
    {B : Type*} [TopologicalSpace B] (base : X→B) (hbase : Continuous base)
    {q : E→B} (hq : IsCoveringMap q) :
    Nonempty (AbstractActualCompleteFlow
      (abstractPulledBackGeo (p:=abstractPullbackStateProjection q base) (Geo:=Geo))) :=
  abstractCompleteCoverFlowActual (abstractPullbackStateCovering q base hq hbase) G hcont

end
end HomogeneousRanders
