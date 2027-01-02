import HomogeneousRanders.AbstractActualRoundSphereMetric
import HomogeneousRanders.ActualSphereMetricTransport

/-! Exact local sphere parametrizations from the original manifold charts.
The restricted chart is represented in a stereographic patch, so both
ambient smooth extensions and the tangent-space bijection are actual. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I) (D : AbstractRoundAtlasDiffeomorphism A)
  (i : I) (s : ℝ) (hs : s*s=1)
local notation "V" => Vec (Fin (n+1))

def abstractRoundPulledDomain : Set (Vec (Fin n)) :=
  {q∈(A.chart i).target | (D.base ((A.chart i).symm q)).val∈actualStereoDomain s}

def abstractRoundPulledCoord (q : Vec (Fin n)) : Vec (Fin n) :=
  actualStereoY s (D.base ((A.chart i).symm q)).val

set_option linter.unusedSectionVars false in
theorem abstractRoundPulledDomainOpen :
    IsOpen (abstractRoundPulledDomain A D i s) := by
  refine isOpen_iff_mem_nhds.mpr (fun q hq=>?_ )
  have hq' : q∈(A.chart i).target := hq.1
  have hc : ContinuousAt (fun p=>(D.base ((A.chart i).symm p)).val) q :=
    continuous_subtype_val.continuousAt.comp (D.base.continuous.continuousAt.comp
      (((A.chart i).continuousOn_invFun q hq').continuousAt ((A.chart i).open_target.mem_nhds hq')))
  exact Filter.inter_mem ((A.chart i).open_target.mem_nhds hq')
    (hc.eventually ((actualStereoDomainOpen s).mem_nhds hq.2))

set_option linter.unusedSectionVars false in
include hs in
theorem abstractRoundPulledCoordSmooth (q : Vec (Fin n))
    (hq : q∈abstractRoundPulledDomain A D i s) :
    ContDiffAt ℝ ∞ (abstractRoundPulledCoord A D i s) q :=
  D.smooth i q hq.1 s hq.2 hs

set_option linter.unusedSectionVars false in
theorem abstractRoundPulledCoordinateInverse (q : Vec (Fin n))
    (hq : q∈abstractRoundPulledDomain A D i s) :
    abstractRoundAtlasCoordinate A D.base.symm s hs i (abstractRoundPulledCoord A D i s q)=q := by
  have hX : actualStereoPointMap s hs (abstractRoundPulledCoord A D i s q)=
      D.base ((A.chart i).symm q) :=
    Subtype.ext (actualStereoRightInverse s hs _ (D.base ((A.chart i).symm q)).property hq.2)
  unfold abstractRoundAtlasCoordinate
  rw [Function.comp_apply,Function.comp_apply,hX,D.base.symm_apply_apply,(A.chart i).right_inv hq.1]

theorem abstractRoundPulledCoordinateDerivativeInverse (q : Vec (Fin n))
    (hq : q∈abstractRoundPulledDomain A D i s) :
    let f := abstractRoundPulledCoord A D i s
    let g := abstractRoundAtlasCoordinate A D.base.symm s hs i
    (fderiv ℝ g (f q)).comp (fderiv ℝ f q)=ContinuousLinearMap.id ℝ (Vec (Fin n)) := by
  let f := abstractRoundPulledCoord A D i s
  let g := abstractRoundAtlasCoordinate A D.base.symm s hs i
  have hX : actualStereoPointMap s hs (f q)=D.base ((A.chart i).symm q) :=
    Subtype.ext (actualStereoRightInverse s hs _ (D.base ((A.chart i).symm q)).property hq.2)
  have hg : ContDiffAt ℝ ∞ g (f q) := D.smoothInv s hs i (f q) (by rw [hX,D.base.symm_apply_apply];exact (A.chart i).map_target hq.1)
  have hf : ContDiffAt ℝ ∞ f q := abstractRoundPulledCoordSmooth A D i s hs q hq
  have he : g∘f=ᶠ[nhds q] id := by
    filter_upwards [(abstractRoundPulledDomainOpen A D i s).mem_nhds hq] with r hr
    exact abstractRoundPulledCoordinateInverse A D i s hs r hr
  have hd := ((hg.differentiableAt (by simp)).hasFDerivAt.comp q
    (hf.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [he.fderiv_eq,fderiv_id] at hd
  exact hd.symm

include hs in
theorem abstractRoundPulledCoordinateDerivativeBijective (q : Vec (Fin n))
    (hq : q∈abstractRoundPulledDomain A D i s) :
    Bijective (fderiv ℝ (abstractRoundPulledCoord A D i s) q) := by
  let f := fderiv ℝ (abstractRoundPulledCoord A D i s) q
  let g := fderiv ℝ (abstractRoundAtlasCoordinate A D.base.symm s hs i) (abstractRoundPulledCoord A D i s q)
  have h := abstractRoundPulledCoordinateDerivativeInverse A D i s hs q hq
  change g.comp f=ContinuousLinearMap.id ℝ (Vec (Fin n)) at h
  have hi : Injective f := by
    intro a b hab
    have ha := congrArg (fun L : Vec (Fin n)→L[ℝ]Vec (Fin n)=>L a) h
    have hb := congrArg (fun L : Vec (Fin n)→L[ℝ]Vec (Fin n)=>L b) h
    change g (f a)=a at ha
    change g (f b)=b at hb
    exact ha.symm.trans ((congrArg g hab).trans hb)
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

def abstractRoundPulledX (q : Vec (Fin n)) : V :=
  actualStereoX s (abstractRoundPulledCoord A D i s q)

set_option linter.unusedSectionVars false in
include hs in
theorem abstractRoundPulledXFormula (q : Vec (Fin n))
    (hq : q∈abstractRoundPulledDomain A D i s) :
    abstractRoundPulledX A D i s q=(D.base ((A.chart i).symm q)).val :=
  actualStereoRightInverse s hs _ (D.base ((A.chart i).symm q)).property hq.2

include hs in
theorem abstractRoundPulledXDerivative (q w : Vec (Fin n))
    (hq : q∈abstractRoundPulledDomain A D i s) :
    fderiv ℝ (abstractRoundPulledX A D i s) q w=
      fderiv ℝ (actualStereoX s) (abstractRoundPulledCoord A D i s q)
        (fderiv ℝ (abstractRoundPulledCoord A D i s) q w) := by
  let f := abstractRoundPulledCoord A D i s
  have hf : ContDiffAt ℝ ∞ f q := abstractRoundPulledCoordSmooth A D i s hs q hq
  have hg := (actualStereoXSmooth s).differentiable (by simp) (f q)
  exact congrArg (fun L : Vec (Fin n)→L[ℝ]V=>L w)
    ((hg.hasFDerivAt.comp q (hf.differentiableAt (by simp)).hasFDerivAt).fderiv)

include hs in
theorem abstractRoundPulledGauge (q w : Vec (Fin n))
    (hq : q∈abstractRoundPulledDomain A D i s) :
    (abstractActualRoundSphereMetric A D).F (abstractRoundPulledX A D i s q)
      (fderiv ℝ (abstractRoundPulledX A D i s) q w)=A.norm i q w := by
  let x := D.base ((A.chart i).symm q)
  let r := abstractRoundPulledCoord A D i s q
  let z := fderiv ℝ (abstractRoundPulledCoord A D i s) q w
  let a := fderiv ℝ (actualStereoX s) r z
  have hx : abstractRoundPulledX A D i s q=x.val := abstractRoundPulledXFormula A D i s hs q hq
  have ha : fderiv ℝ (abstractRoundPulledX A D i s) q w=a :=
    abstractRoundPulledXDerivative A D i s hs q w hq
  have hTan : Tangent x.val a := by
    rw [←hx];exact actualStereoXTangent s hs r z
  have hi : D.base.symm x∈(A.chart i).source := by
    unfold x;rw [D.base.symm_apply_apply];exact (A.chart i).map_target hq.1
  change abstractRoundMetricExtension A D _ _=_
  rw [hx,ha,abstractRoundMetricAtTangent A D i s hs x a hTan hq.2 hi]
  change A.norm i
    (abstractRoundAtlasCoordinate A D.base.symm s hs i r)
    (fderiv ℝ (abstractRoundAtlasCoordinate A D.base.symm s hs i) r
      (fderiv ℝ (actualStereoY s) x.val a))=_
  rw [←hx,show abstractRoundPulledX A D i s q=actualStereoX s r from rfl]
  rw [actualStereoDifferentialLeftInverse s hs,abstractRoundPulledCoordinateInverse A D i s hs q hq]
  have h := congrArg (fun L : Vec (Fin n)→L[ℝ]Vec (Fin n)=>L w)
    (abstractRoundPulledCoordinateDerivativeInverse A D i s hs q hq)
  change (fderiv ℝ (abstractRoundAtlasCoordinate A D.base.symm s hs i) r) z=w at h
  rw [h]

end
end HomogeneousRanders
