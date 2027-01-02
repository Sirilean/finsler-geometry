import HomogeneousRanders.AbstractActualRoundCoordinateTransport
import HomogeneousRanders.ActualSpherePullbackMetric

/-! The true general-atlas metric transferred by a genuine
smooth round-sphere diffeomorphism. Normalize the ambient base
and project the ambient fibre, then evaluate the actual
coordinate gauge via the derivative of the smooth inverse
conjugacy. Chart independence and nonvanishing are derived
from the genuine transition identities. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff BigOperators
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (D : AbstractRoundAtlasDiffeomorphism A)
local notation "V" => Vec (Fin (n+1))

def abstractRoundMetricCoordinateGauge (i : I) (s : ℝ) (hs : s*s=1)
    (x : RoundSphereType n) (y : V) : ℝ :=
  let q := actualStereoY s x.val
  let f := abstractRoundAtlasCoordinate A D.base.symm s hs i
  A.norm i (f q) (fderiv ℝ f q (fderiv ℝ (actualStereoY s) x.val y))

theorem abstractRoundMetricCoordinateGaugeIndependent
    (i j : I) (s t : ℝ) (hs : s*s=1) (ht : t*t=1)
    (x : RoundSphereType n) (y : V) (hy : Tangent x.val y)
    (hxs : x.val∈actualStereoDomain s) (hxt : x.val∈actualStereoDomain t)
    (hi : D.base.symm x∈(A.chart i).source) (hj : D.base.symm x∈(A.chart j).source) :
    abstractRoundMetricCoordinateGauge A D j t ht x y=abstractRoundMetricCoordinateGauge A D i s hs x y := by
  let q := actualStereoY s x.val
  let r := actualStereoY t x.val
  let f := abstractRoundAtlasCoordinate A D.base.symm s hs i
  let g := abstractRoundAtlasCoordinate A D.base.symm t ht j
  have hq : actualStereoPointMap s hs q=x := Subtype.ext (actualStereoRightInverse s hs x.val x.property hxs)
  have hr : actualStereoPointMap t ht r=x := Subtype.ext (actualStereoRightInverse t ht x.val x.property hxt)
  have hf : f q=A.chart i (D.base.symm x) := by unfold f abstractRoundAtlasCoordinate;rw [Function.comp_apply,Function.comp_apply,hq]
  have hg : g r=A.chart j (D.base.symm x) := by unfold g abstractRoundAtlasCoordinate;rw [Function.comp_apply,Function.comp_apply,hr]
  have hbase : g r=abstractChartTransition A i j (f q) := by
    rw [hf,hg];unfold abstractChartTransition;rw [Function.comp_apply,(A.chart i).left_inv hi]
  have hD := abstractRoundAtlasCoordinateChange A D s t hs ht i j x hxs hxt hi hj y hy
  unfold abstractRoundMetricCoordinateGauge
  change A.norm j (g r) (fderiv ℝ g r (fderiv ℝ (actualStereoY t) x.val y))=
    A.norm i (f q) (fderiv ℝ f q (fderiv ℝ (actualStereoY s) x.val y))
  rw [hbase,hD]
  exact A.normTransition i j (f q) _ (by rw [hf];exact (A.chart i).map_source hi)
    (by rw [hf,(A.chart i).left_inv hi];exact hj)

def abstractRoundMetricExtension (x y : V) : ℝ :=
  if h : x=0 then 0
  else
    let z := sphereNormalizePoint x h
    let s := Classical.choose (actualStereoTwoCover z)
    let hs := (Classical.choose_spec (actualStereoTwoCover z)).1
    let i := Classical.choose (A.cover (D.base.symm z))
    abstractRoundMetricCoordinateGauge A D i s hs z (tangentProjection x y)

theorem abstractRoundMetricExtensionFormula (x y : V) (hx : x≠0)
    (i : I) (s : ℝ) (hs : s*s=1)
    (hxs : (sphereNormalizePoint x hx).val∈actualStereoDomain s)
    (hi : D.base.symm (sphereNormalizePoint x hx)∈(A.chart i).source) :
    abstractRoundMetricExtension A D x y=
      abstractRoundMetricCoordinateGauge A D i s hs (sphereNormalizePoint x hx) (tangentProjection x y) := by
  let z := sphereNormalizePoint x hx
  let s₀ := Classical.choose (actualStereoTwoCover z)
  let hs₀ := (Classical.choose_spec (actualStereoTwoCover z)).1
  let i₀ := Classical.choose (A.cover (D.base.symm z))
  have hTan : Tangent z.val (tangentProjection x y) := by
    change dot ((roundLength x)⁻¹ • x) (tangentProjection x y)=0
    rw [dotSmulLeft,actualRawProjectionNormal x y (roundDotSelfPositive x hx).ne',mul_zero]
  unfold abstractRoundMetricExtension
  rw [dif_neg hx]
  exact abstractRoundMetricCoordinateGaugeIndependent A D i i₀ s s₀ hs hs₀ z _ hTan hxs
    (Classical.choose_spec (actualStereoTwoCover z)).2 hi (Classical.choose_spec (A.cover (D.base.symm z)))

theorem abstractRoundMetricAtTangent (i : I) (s : ℝ) (hs : s*s=1)
    (x : RoundSphereType n) (y : V) (hy : Tangent x.val y)
    (hxs : x.val∈actualStereoDomain s) (hi : D.base.symm x∈(A.chart i).source) :
    abstractRoundMetricExtension A D x.val y=abstractRoundMetricCoordinateGauge A D i s hs x y := by
  have hx : x.val≠0 := by intro h;have h' := x.property;rw [h] at h';norm_num [OnSphere,dot] at h'
  rw [abstractRoundMetricExtensionFormula A D x.val y hx i s hs
    (by rwa [sphereNormalizePoint_onSphere]) (by rwa [sphereNormalizePoint_onSphere]),
    sphereNormalizePoint_onSphere,projectionTangentIdentity x.val y x.property hy]

theorem abstractRoundMetricCoordinateLinearInjective (i : I) (s : ℝ) (hs : s*s=1)
    (x : RoundSphereType n) (hxs : x.val∈actualStereoDomain s) (hi : D.base.symm x∈(A.chart i).source)
    (y : V) (hy : Tangent x.val y) (hne : y≠0) :
    fderiv ℝ (abstractRoundAtlasCoordinate A D.base.symm s hs i) (actualStereoY s x.val)
      (fderiv ℝ (actualStereoY s) x.val y)≠0 := by
  let q := actualStereoY s x.val
  have hxq : actualStereoPointMap s hs q=x := Subtype.ext (actualStereoRightInverse s hs x.val x.property hxs)
  have hI := abstractRoundAtlasCoordinateDerivativeInjective A D s hs i q (by rwa [hxq])
  intro h
  have hzero : fderiv ℝ (actualStereoY s) x.val y=0 := hI (by rwa [map_zero])
  have hInv := actualStereoDifferentialRightInverse s hs q y
    (by rw [show actualStereoX s q=x.val from congrArg Subtype.val hxq];exact hy)
  rw [show actualStereoX s q=x.val from congrArg Subtype.val hxq,hzero,map_zero] at hInv
  exact hne hInv.symm

end
end HomogeneousRanders
