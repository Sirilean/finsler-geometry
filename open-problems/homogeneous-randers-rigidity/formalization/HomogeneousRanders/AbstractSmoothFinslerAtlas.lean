import HomogeneousRanders.AbstractUniversalSphereDeckQuotient
import HomogeneousRanders.CanonicalSpraySmooth

/-! A genuine finite-dimensional smooth Finsler atlas on a general
Hausdorff manifold. The data are actual open coordinate
homeomorphisms, ordinary smooth transition maps, local norms and
their derivative compatibility. No geodesic, flag-curvature or
exponential theorem is a field of this metric structure. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] {I : Type v}

def abstractCoordinateEnergy (N : LocalL n) : LocalL n :=
  fun q w=>(N q w)^2/2

structure AbstractSmoothFinslerAtlas (n : ℕ) (M : Type u) [TopologicalSpace M] (I : Type v) where
  chart : I→OpenPartialHomeomorph M (Vec (Fin n))
  cover : ∀ x : M,∃ i : I,x∈(chart i).source
  transitionSmooth : ∀ i j q,q∈(chart i).target→(chart i).symm q∈(chart j).source→
    ContDiffAt ℝ ∞ (chart j ∘ (chart i).symm) q
  norm : I→LocalL n
  normContinuous : ∀ i,ContinuousOn (Function.uncurry (norm i))
    {z : Vec (Fin n)×Vec (Fin n) | z.1∈(chart i).target}
  normSlitSmooth : ∀ i q w,q∈(chart i).target→w≠0→
    ContDiffAt ℝ ∞ (Function.uncurry (norm i)) (q,w)
  normZero : ∀ i q,q∈(chart i).target→norm i q 0=0
  normPositive : ∀ i q w,q∈(chart i).target→w≠0→0<norm i q w
  normHomogeneous : ∀ i q w r,q∈(chart i).target→0<r→norm i q (r • w)=r*norm i q w
  strongConvex : ∀ i q w a,q∈(chart i).target→w≠0→a≠0→
    0<bilinear (gMatrix (abstractCoordinateEnergy (norm i)) q w) a a
  normTransition : ∀ i j q w,q∈(chart i).target→(chart i).symm q∈(chart j).source→
    norm j ((chart j) ((chart i).symm q))
      (fderiv ℝ (chart j ∘ (chart i).symm) q w)=norm i q w

variable (A : AbstractSmoothFinslerAtlas n M I)

def abstractChartTransition (i j : I) : Vec (Fin n)→Vec (Fin n) :=
  A.chart j ∘ (A.chart i).symm

theorem abstractChartTransitionSelfDerivative (i : I) (q : Vec (Fin n))
    (hq : q∈(A.chart i).target) :
    fderiv ℝ (abstractChartTransition A i i) q=ContinuousLinearMap.id ℝ (Vec (Fin n)) := by
  have he : abstractChartTransition A i i=ᶠ[nhds q] id := by
    filter_upwards [(A.chart i).open_target.mem_nhds hq] with z hz
    exact (A.chart i).right_inv hz
  rw [he.fderiv_eq]
  exact fderiv_id

theorem abstractChartTransitionTarget (i j : I) (q : Vec (Fin n))
    (h : (A.chart i).symm q∈(A.chart j).source) :
    abstractChartTransition A i j q∈(A.chart j).target :=
  (A.chart j).map_source h

theorem abstractChartTransitionBase (i j : I) (q : Vec (Fin n))
    (h : (A.chart i).symm q∈(A.chart j).source) :
    (A.chart j).symm (abstractChartTransition A i j q)=(A.chart i).symm q :=
  (A.chart j).left_inv h

theorem abstractChartTransitionDerivativeComp (i j k : I) (q : Vec (Fin n))
    (hq : q∈(A.chart i).target)
    (hj : (A.chart i).symm q∈(A.chart j).source)
    (hk : (A.chart i).symm q∈(A.chart k).source) (w : Vec (Fin n)) :
    fderiv ℝ (abstractChartTransition A j k) (abstractChartTransition A i j q)
        (fderiv ℝ (abstractChartTransition A i j) q w)=
      fderiv ℝ (abstractChartTransition A i k) q w := by
  let f := abstractChartTransition A i j
  let g := abstractChartTransition A j k
  let l := abstractChartTransition A i k
  have hi : ContinuousWithinAt (A.chart i).symm (A.chart i).target q :=
    (A.chart i).continuousOn_invFun q hq
  have hi' := hi.continuousAt ((A.chart i).open_target.mem_nhds hq)
  have hnear : ∀ᶠ z in nhds q,(A.chart i).symm z∈(A.chart j).source :=
    hi'.eventually ((A.chart j).open_source.mem_nhds hj)
  have he : (g ∘ f)=ᶠ[nhds q] l := by
    filter_upwards [hnear] with z hz
    change A.chart k ((A.chart j).symm (A.chart j ((A.chart i).symm z)))=
      A.chart k ((A.chart i).symm z)
    rw [(A.chart j).left_inv hz]
  have hf := A.transitionSmooth i j q hq hj
  have hg := A.transitionSmooth j k (f q) (abstractChartTransitionTarget A i j q hj)
    (by rw [abstractChartTransitionBase A i j q hj];exact hk)
  have hd := ((hg.differentiableAt (by simp)).hasFDerivAt.comp q
    (hf.differentiableAt (by simp)).hasFDerivAt).fderiv
  change fderiv ℝ g (f q) (fderiv ℝ f q w)=fderiv ℝ l q w
  change fderiv ℝ (g ∘ f) q = (fderiv ℝ g (f q)).comp (fderiv ℝ f q) at hd
  rw [←he.fderiv_eq,hd]
  rfl

/-- The actual chart state, including the coordinate domain. -/
abbrev AbstractLocalTangentState (A : AbstractSmoothFinslerAtlas n M I) :=
  Σ i : I, (A.chart i).target × Vec (Fin n)

def abstractLocalStateBase (z : AbstractLocalTangentState A) : M :=
  (A.chart z.1).symm z.2.1.val

def abstractLocalStateNorm (z : AbstractLocalTangentState A) : ℝ :=
  A.norm z.1 z.2.1.val z.2.2

def abstractLocalTangentRel (z w : AbstractLocalTangentState A) : Prop :=
  abstractLocalStateBase A z=abstractLocalStateBase A w ∧
    w.2.2=fderiv ℝ (abstractChartTransition A z.1 w.1) z.2.1.val z.2.2

theorem abstractLocalTangentSameCoordinate (z w : AbstractLocalTangentState A)
    (h : abstractLocalStateBase A z=abstractLocalStateBase A w) :
    abstractChartTransition A z.1 w.1 z.2.1.val=w.2.1.val := by
  change A.chart w.1 (abstractLocalStateBase A z)=w.2.1.val
  rw [h]
  exact (A.chart w.1).right_inv w.2.1.property

theorem abstractLocalStateInChart (z w : AbstractLocalTangentState A)
    (h : abstractLocalStateBase A z=abstractLocalStateBase A w) :
    abstractLocalStateBase A z∈(A.chart w.1).source := by
  rw [h]
  exact (A.chart w.1).map_target w.2.1.property

def abstractTangentSetoid : Setoid (AbstractLocalTangentState A) where
  r := abstractLocalTangentRel A
  iseqv := by
    constructor
    · intro z
      exact ⟨rfl,by rw [abstractChartTransitionSelfDerivative A z.1 z.2.1.val z.2.1.property];rfl⟩
    · intro z w h
      refine ⟨h.1.symm,?_⟩
      have hz := abstractLocalStateInChart A z z rfl
      have hw := abstractLocalStateInChart A z w h.1
      rw [h.2,←abstractLocalTangentSameCoordinate A z w h.1,
        abstractChartTransitionDerivativeComp A z.1 w.1 z.1 z.2.1.val z.2.1.property hw hz,
        abstractChartTransitionSelfDerivative A z.1 z.2.1.val z.2.1.property]
      rfl
    · intro z w u h h'
      refine ⟨h.1.trans h'.1,?_⟩
      rw [h'.2,h.2,←abstractLocalTangentSameCoordinate A z w h.1]
      exact abstractChartTransitionDerivativeComp A z.1 w.1 u.1 z.2.1.val z.2.1.property
        (abstractLocalStateInChart A z w h.1)
        (abstractLocalStateInChart A z u (h.1.trans h'.1)) z.2.2

abbrev AbstractManifoldTangent := Quotient (abstractTangentSetoid A)

def abstractTangentBase : AbstractManifoldTangent A→M :=
  Quotient.lift (abstractLocalStateBase A) (fun _ _ h=>h.1)

def abstractTangentNorm : AbstractManifoldTangent A→ℝ :=
  Quotient.lift (abstractLocalStateNorm A) (fun z w h=>by
    have he := A.normTransition z.1 w.1 z.2.1.val z.2.2 z.2.1.property
      (abstractLocalStateInChart A z w h.1)
    change A.norm w.1 (abstractChartTransition A z.1 w.1 z.2.1.val) (fderiv ℝ (abstractChartTransition A z.1 w.1) z.2.1.val z.2.2) = A.norm z.1 z.2.1.val z.2.2 at he
    rw [←h.2,abstractLocalTangentSameCoordinate A z w h.1] at he
    exact he.symm)

abbrev AbstractManifoldUnitState := {z : AbstractManifoldTangent A // abstractTangentNorm A z=1}

end
end HomogeneousRanders
