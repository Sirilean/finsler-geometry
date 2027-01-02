import HomogeneousRanders.AbstractAtlasHomogeneousComplete

/-! The true covering manifold atlas is obtained by pulling back
ordinary base charts through genuine local sheets. Its chart
transition is locally the corresponding downstairs chart
transition, so smoothness, norm compatibility, positive Hessian
and constant flag curvature are inherited by the actual atlas. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v w
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
  {E : Type w} [TopologicalSpace E] [T2Space E] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I) (p : E→M)

structure AbstractCoverAtlasIndex (A : AbstractSmoothFinslerAtlas n M I) (p : E→M) where
  i : I
  sheet : OpenPartialHomeomorph E M
  over : p=sheet

def abstractCoverAtlasChart (j : AbstractCoverAtlasIndex A p) :
    OpenPartialHomeomorph E (Vec (Fin n)) :=
  j.sheet.trans (A.chart j.i)

theorem abstractCoverAtlasChartTarget (j : AbstractCoverAtlasIndex A p)
    (q : Vec (Fin n)) (hq : q∈(abstractCoverAtlasChart A p j).target) :
    q∈(A.chart j.i).target := by have _m : T2Space M := inferInstance; have _e : T2Space E := inferInstance; exact hq.1

theorem abstractCoverAtlasChartBase (j : AbstractCoverAtlasIndex A p)
    (q : Vec (Fin n)) (hq : q∈(abstractCoverAtlasChart A p j).target) :
    p ((abstractCoverAtlasChart A p j).symm q)=(A.chart j.i).symm q := by
  have _m : T2Space M := inferInstance
  have _e : T2Space E := inferInstance
  change p (j.sheet.symm ((A.chart j.i).symm q))=_
  rw [congrFun j.over (j.sheet.symm ((A.chart j.i).symm q))]
  exact j.sheet.right_inv hq.2

theorem abstractCoverAtlasChartForward (j : AbstractCoverAtlasIndex A p) (x : E) :
    abstractCoverAtlasChart A p j x=A.chart j.i (p x) := by
  have _m : T2Space M := inferInstance
  have _e : T2Space E := inferInstance
  change A.chart j.i (j.sheet x)=A.chart j.i (p x)
  exact congrArg (A.chart j.i) (congrFun j.over x).symm

theorem abstractCoverAtlasTransitionNear (j k : AbstractCoverAtlasIndex A p)
    (q : Vec (Fin n)) (hq : q∈(abstractCoverAtlasChart A p j).target)
    (hk : (abstractCoverAtlasChart A p j).symm q∈(abstractCoverAtlasChart A p k).source) :
    (abstractCoverAtlasChart A p k ∘ (abstractCoverAtlasChart A p j).symm)=ᶠ[nhds q]
      (abstractChartTransition A j.i k.i) := by
  have _overlap := hk
  filter_upwards [(abstractCoverAtlasChart A p j).open_target.mem_nhds hq] with r hr
  change abstractCoverAtlasChart A p k ((abstractCoverAtlasChart A p j).symm r)=_
  rw [abstractCoverAtlasChartForward A p k,abstractCoverAtlasChartBase A p j r hr]
  rfl

theorem abstractCoverAtlasTransitionSource (j k : AbstractCoverAtlasIndex A p)
    (q : Vec (Fin n)) (hq : q∈(abstractCoverAtlasChart A p j).target)
    (hk : (abstractCoverAtlasChart A p j).symm q∈(abstractCoverAtlasChart A p k).source) :
    (A.chart j.i).symm q∈(A.chart k.i).source := by
  rw [←abstractCoverAtlasChartBase A p j q hq,congrFun k.over ((abstractCoverAtlasChart A p j).symm q)]
  exact hk.2

/-- A genuine local-homeomorphic covering has the pulled-back
Finsler atlas. This chart construction gives the natural smooth
structure upstairs, not a chosen arbitrary sphere smooth model. -/
def abstractPullbackFinslerAtlas (hLocal : IsLocalHomeomorph p) :
    AbstractSmoothFinslerAtlas n E (AbstractCoverAtlasIndex A p) where
  chart := abstractCoverAtlasChart A p
  cover := fun x=>by
    obtain ⟨e,he,hp⟩ := hLocal x
    obtain ⟨i,hi⟩ := A.cover (p x)
    refine ⟨⟨i,e,hp⟩,?_⟩
    exact ⟨he,by change e x ∈ (A.chart i).source; rwa [←hp]⟩
  transitionSmooth := fun j k q hq hk=>by
    have h := A.transitionSmooth j.i k.i q
      (abstractCoverAtlasChartTarget A p j q hq)
      (abstractCoverAtlasTransitionSource A p j k q hq hk)
    exact h.congr_of_eventuallyEq (abstractCoverAtlasTransitionNear A p j k q hq hk)
  norm := fun j=>A.norm j.i
  normContinuous := fun j=>(A.normContinuous j.i).mono
    (fun z hz=>abstractCoverAtlasChartTarget A p j z.1 hz)
  normSlitSmooth := fun j q w hq hw=>A.normSlitSmooth j.i q w
    (abstractCoverAtlasChartTarget A p j q hq) hw
  normZero := fun j q hq=>A.normZero j.i q (abstractCoverAtlasChartTarget A p j q hq)
  normPositive := fun j q w hq hw=>A.normPositive j.i q w
    (abstractCoverAtlasChartTarget A p j q hq) hw
  normHomogeneous := fun j q w r hq hr=>A.normHomogeneous j.i q w r
    (abstractCoverAtlasChartTarget A p j q hq) hr
  strongConvex := fun j q w v hq hw hv=>A.strongConvex j.i q w v
    (abstractCoverAtlasChartTarget A p j q hq) hw hv
  normTransition := fun j k q w hq hk=>by
    have he := abstractCoverAtlasTransitionNear A p j k q hq hk
    change A.norm k.i ((abstractCoverAtlasChart A p k ∘ (abstractCoverAtlasChart A p j).symm) q)
      (fderiv ℝ (abstractCoverAtlasChart A p k ∘ (abstractCoverAtlasChart A p j).symm) q w)=A.norm j.i q w
    rw [he.eq_of_nhds,he.fderiv_eq]
    exact A.normTransition j.i k.i q w (abstractCoverAtlasChartTarget A p j q hq)
      (abstractCoverAtlasTransitionSource A p j k q hq hk)

theorem abstractPullbackAtlasConstantFlag (hLocal : IsLocalHomeomorph p) (κ : ℝ)
    (hK : AbstractAtlasConstantFlag A κ) :
    AbstractAtlasConstantFlag (abstractPullbackFinslerAtlas A p hLocal) κ := by
  intro j q v hq hv
  exact hK j.i q v (abstractCoverAtlasChartTarget A p j q hq) hv

end
end HomogeneousRanders
