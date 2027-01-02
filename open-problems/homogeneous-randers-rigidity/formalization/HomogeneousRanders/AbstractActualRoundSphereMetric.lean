import HomogeneousRanders.AbstractActualRoundMetricTransport

/-! The transferred metric is an actual SphereMetric in the
original standard-sphere model. All slit regularity and
positive Hessian fields follow from the genuine coordinate
gauge and invertible tangent transport; no arbitrary ambient
extension or curvature condition is assumed. -/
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

theorem abstractRoundMetricExtensionSmooth :
    ContDiffOn ℝ ∞ (Function.uncurry (abstractRoundMetricExtension A D)) slitAmbient := by
  intro z hz
  have hx : z.1≠0 := by intro h;have hh:=hz.1;rw [h] at hh;simp [dot] at hh
  let x := sphereNormalizePoint z.1 hx
  let y := tangentProjection z.1 z.2
  have hy : Tangent x.val y := by
    change dot ((roundLength z.1)⁻¹ • z.1) y=0
    rw [dotSmulLeft,actualRawProjectionNormal z.1 z.2 (ne_of_gt hz.1),mul_zero]
  obtain ⟨s,hs,hxs⟩ := actualStereoTwoCover x
  obtain ⟨i,hi⟩ := A.cover (D.base.symm x)
  let f := abstractRoundAtlasCoordinate A D.base.symm s hs i
  let q := actualStereoY s x.val
  let a := fun p : V×V=>actualStereoY s (actualNormalizedBase p.1)
  let b := fun p : V×V=>fderiv ℝ (actualStereoY s) (actualNormalizedBase p.1) (tangentProjection p.1 p.2)
  have hX : ContDiffAt ℝ ∞ (fun p : V×V=>actualNormalizedBase p.1) z :=
    (actualNormalizedBaseSmoothAt z.1 hx).comp z contDiffAt_fst
  have hY : ContDiffAt ℝ ∞ (fun p : V×V=>tangentProjection p.1 p.2) z :=
    actualRawProjectionSmoothAt z.1 z.2 (ne_of_gt hz.1)
  have hStereo : ContDiffAt ℝ ∞ (actualStereoY s) (actualNormalizedBase z.1) :=
    actualStereoYSmoothAt s x.val hxs
  have ha : ContDiffAt ℝ ∞ a z := by
    change ContDiffAt ℝ ∞ ((actualStereoY s) ∘ (fun p : V×V => actualNormalizedBase p.1)) z
    exact hStereo.comp z hX
  have hb : ContDiffAt ℝ ∞ b z := ((hStereo.fderiv_right (by simp)).comp z hX).clm_apply hY
  have hxq : actualStereoPointMap s hs q=x := Subtype.ext (actualStereoRightInverse s hs x.val x.property hxs)
  have hf : ContDiffAt ℝ ∞ f q := D.smoothInv s hs i q (by rwa [hxq])
  have hbase : f q∈(A.chart i).target := by
    unfold f abstractRoundAtlasCoordinate
    rw [Function.comp_apply,Function.comp_apply,hxq]
    exact (A.chart i).map_source hi
  have hvel : fderiv ℝ f q (b z)≠0 :=
    abstractRoundMetricCoordinateLinearInjective A D i s hs x hxs hi y hy hz.2
  have hG := (A.normSlitSmooth i (f q) (fderiv ℝ f q (b z)) hbase hvel).comp z
    ((hf.comp z ha).prodMk (((hf.fderiv_right (by simp)).comp z ha).clm_apply hb))
  have hNearX : ∀ᶠ p : V×V in nhds z,p.1≠0 :=
    continuous_fst.continuousAt.eventually_ne hx
  have hNearStereo : ∀ᶠ p : V×V in nhds z,actualNormalizedBase p.1∈actualStereoDomain s :=
    hX.continuousAt.eventually ((actualStereoDomainOpen s).mem_nhds hxs)
  let normX := fun (p : V×V)=>if h : p.1=0 then x else sphereNormalizePoint p.1 h
  have hNormX : ContinuousAt normX z := by
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    apply hX.continuousAt.congr_of_eventuallyEq
    filter_upwards [hNearX] with p hp
    simp [normX,hp,actualNormalizedBase,sphereNormalizePoint,Function.comp_apply]
  have hNearI : ∀ᶠ p : V×V in nhds z,D.base.symm (normX p)∈(A.chart i).source :=
    (D.base.symm.continuous.continuousAt.comp hNormX).eventually
      (by simpa [normX,hx] using (A.chart i).open_source.mem_nhds hi)
  apply (hG.congr_of_eventuallyEq _).contDiffWithinAt
  filter_upwards [hNearX,hNearStereo,hNearI] with p hp hps hpi
  change abstractRoundMetricExtension A D p.1 p.2 = A.norm i (f (a p)) (fderiv ℝ f (a p) (b p))
  rw [abstractRoundMetricExtensionFormula A D p.1 p.2 hp i s hs hps (by simpa [normX,hp] using hpi)]
  rfl

theorem abstractRoundMetricExtensionZero (x : V) (hx : OnSphere x) :
    abstractRoundMetricExtension A D x 0=0 := by
  let z : RoundSphereType n := ⟨x,hx⟩
  obtain ⟨s,hs,hxs⟩ := actualStereoTwoCover z
  obtain ⟨i,hi⟩ := A.cover (D.base.symm z)
  rw [abstractRoundMetricAtTangent A D i s hs z 0 (by simp [Tangent,dot]) hxs hi]
  unfold abstractRoundMetricCoordinateGauge
  dsimp only
  simp only [map_zero]
  exact A.normZero i _ ((A.chart i).map_source (by
    rw [Function.comp_apply, show actualStereoPointMap s hs (actualStereoY s z.val)=z from
      Subtype.ext (actualStereoRightInverse s hs z.val z.property hxs)];exact hi))

theorem abstractRoundMetricExtensionPositive (x y : V) (hx : OnSphere x)
    (hy : Tangent x y) (hne : y≠0) : 0<abstractRoundMetricExtension A D x y := by
  let z : RoundSphereType n := ⟨x,hx⟩
  obtain ⟨s,hs,hxs⟩ := actualStereoTwoCover z
  obtain ⟨i,hi⟩ := A.cover (D.base.symm z)
  rw [abstractRoundMetricAtTangent A D i s hs z y hy hxs hi]
  unfold abstractRoundMetricCoordinateGauge
  apply A.normPositive
  · exact (A.chart i).map_source (by rw [Function.comp_apply, show actualStereoPointMap s hs (actualStereoY s z.val)=z from
      Subtype.ext (actualStereoRightInverse s hs z.val z.property hxs)];exact hi)
  · exact abstractRoundMetricCoordinateLinearInjective A D i s hs z hxs hi y hy hne

theorem abstractRoundMetricExtensionHomogeneous (x y : V) (r : ℝ)
    (hx : OnSphere x) (hy : Tangent x y) (hr : 0<r) :
    abstractRoundMetricExtension A D x (r • y)=r*abstractRoundMetricExtension A D x y := by
  let z : RoundSphereType n := ⟨x,hx⟩
  obtain ⟨s,hs,hxs⟩ := actualStereoTwoCover z
  obtain ⟨i,hi⟩ := A.cover (D.base.symm z)
  rw [abstractRoundMetricAtTangent A D i s hs z (r • y) (tangentScaled x y r hy) hxs hi,
    abstractRoundMetricAtTangent A D i s hs z y hy hxs hi]
  unfold abstractRoundMetricCoordinateGauge
  dsimp only
  simp only [map_smul]
  rw [A.normHomogeneous]
  · exact (A.chart i).map_source (by rw [Function.comp_apply, show actualStereoPointMap s hs (actualStereoY s z.val)=z from
      Subtype.ext (actualStereoRightInverse s hs z.val z.property hxs)];exact hi)
  · exact hr

theorem abstractRoundMetricExtensionHessian (x y u : V) (hx : OnSphere x)
    (hy : Tangent x y) (hyn : y≠0) (hu : Tangent x u) (hun : u≠0) :
    0<fibreHessian (abstractRoundMetricExtension A D) x y u u := by
  let z : RoundSphereType n := ⟨x,hx⟩
  obtain ⟨s,hs,hxs⟩ := actualStereoTwoCover z
  obtain ⟨i,hi⟩ := A.cover (D.base.symm z)
  let q := actualStereoY s x
  let f := abstractRoundAtlasCoordinate A D.base.symm s hs i
  let L : V→L[ℝ]Vec (Fin n) := (fderiv ℝ f q).comp
    ((fderiv ℝ (actualStereoY s) x).comp ((tangentInclusionCLM x).comp
      (tangentProjectionLinear x hx).toContinuousLinearMap))
  let G := abstractAtlasEnergy A i (f q)
  have hLy : L y=fderiv ℝ f q (fderiv ℝ (actualStereoY s) x y) := by
    change _=_
    simp only [L,ContinuousLinearMap.comp_apply]
    rw [show (tangentInclusionCLM x) ((tangentProjectionLinear x hx).toContinuousLinearMap y)=y from
      projectionTangentIdentity x y hx hy]
  have hLu : L u=fderiv ℝ f q (fderiv ℝ (actualStereoY s) x u) := by
    simp only [L,ContinuousLinearMap.comp_apply]
    rw [show (tangentInclusionCLM x) ((tangentProjectionLinear x hx).toContinuousLinearMap u)=u from
      projectionTangentIdentity x u hx hu]
  have hLyn : L y≠0 := by rw [hLy];exact abstractRoundMetricCoordinateLinearInjective A D i s hs z hxs hi y hy hyn
  have hLun : L u≠0 := by rw [hLu];exact abstractRoundMetricCoordinateLinearInjective A D i s hs z hxs hi u hu hun
  have hq : f q∈(A.chart i).target := (A.chart i).map_source (by
    rw [Function.comp_apply,show actualStereoPointMap s hs q=z from
      Subtype.ext (actualStereoRightInverse s hs z.val z.property hxs)]
    exact hi)
  have he : energy (abstractRoundMetricExtension A D) x=G ∘ L := by
    funext a
    have hxne : x≠0 := by intro h;rw [h] at hx;norm_num [OnSphere,dot] at hx
    unfold energy
    rw [abstractRoundMetricExtensionFormula A D x a hxne i s hs
      (by rwa [sphereNormalizePoint_onSphere z]) (by rwa [sphereNormalizePoint_onSphere z]),
      sphereNormalizePoint_onSphere z]
    rfl
  have hGS : ContDiffAt ℝ ∞ G (L y) := (abstractAtlasEnergySmooth A i (f q) (L y) hq hLyn).comp _
    (show ContDiffAt ℝ ∞ (fun a : Vec (Fin n)=>(f q,a)) (L y) from by fun_prop)
  have hessianEq : fderiv ℝ (fderiv ℝ (G ∘ L)) y u u =
      fderiv ℝ (fderiv ℝ G) (L y) (L u) (L u) := by
    let C := (ContinuousLinearMap.compL ℝ V (Vec (Fin n)) ℝ).flip L
    have h1 : ContDiffAt ℝ 1 G (L y) := hGS.of_le (by simp)
    have heD : fderiv ℝ (G ∘ L) =ᶠ[nhds y] C ∘ fderiv ℝ G ∘ L := by
      filter_upwards [L.continuous.continuousAt.eventually (h1.eventually (by simp))] with t ht
      exact ((ht.differentiableAt le_rfl).hasFDerivAt.comp t L.hasFDerivAt).fderiv
    have h2 : ContDiffAt ℝ ∞ (fderiv ℝ G) (L y) := hGS.fderiv_right (by simp)
    have hd := C.hasFDerivAt.comp y (((h2.differentiableAt (by simp)).hasFDerivAt).comp y L.hasFDerivAt)
    rw [heD.fderiv_eq, hd.fderiv]
    rfl
  have hPos := A.strongConvex i (f q) (L y) (L u) hq hLyn hLun
  let H := fderiv ℝ (fderiv ℝ G) (L y)
  have hMatrix : ∀ a b,gMatrix (abstractAtlasEnergy A i) (f q) (L y) a b=H (localBasis b) (localBasis a) := by
    intro a b
    unfold gMatrix dY
    let e := localBasis a
    have hd := ((hGS.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
    have hall := hd.clm_apply (hasFDerivAt_const e (L y))
    have hder := hall.fderiv
    change fderiv ℝ (fun z => fderiv ℝ G z e) (L y) (localBasis b)=_
    rw [hder]
    simp [H,e]
  have hH : H (L u) (L u)=bilinear (gMatrix (abstractAtlasEnergy A i) (f q) (L y)) (L u) (L u) := by
    rw [hessianBilinearExpansion]
    unfold bilinear
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [hMatrix]
    ring
  unfold fibreHessian
  rw [he,hessianEq]
  change 0 < H (L u) (L u)
  rw [hH]
  exact hPos

def abstractActualRoundSphereMetric : SphereMetric (Fin (n+1)) where
  F := abstractRoundMetricExtension A D
  smoothSlit := abstractRoundMetricExtensionSmooth A D
  zero := abstractRoundMetricExtensionZero A D
  positive := abstractRoundMetricExtensionPositive A D
  posHomogeneous := abstractRoundMetricExtensionHomogeneous A D
  strongConvex := abstractRoundMetricExtensionHessian A D

end
end HomogeneousRanders
