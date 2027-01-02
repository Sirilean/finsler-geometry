import HomogeneousRanders.ActualArbitraryIsometryChart
import HomogeneousRanders.IntrinsicGradientDerivative
import HomogeneousRanders.ActualNavigationUnitBall

/-! A genuine pullback SphereMetric from an arbitrary smooth
sphere diffeomorphism. Its ambient extension normalizes the
base and projects the fibre before applying the actual tangent
derivative. This avoids the false assumption that an arbitrary
ambient extension of a sphere diffeomorphism is nonsingular
away from the sphere. On every actual tangent state it is exactly
the original pullbackNorm. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set
variable {ι : Type*} [Fintype ι]

def actualNormalizedBase (x : Vec ι) : Vec ι :=
  (roundLength x)⁻¹ • x

theorem actualLinearPullbackHessian {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (E : V → ℝ) (L : V →L[ℝ] V) (y u v : V) (hE : ContDiffAt ℝ ∞ E (L y)) :
    fderiv ℝ (fderiv ℝ (E ∘ L)) y u v =
      fderiv ℝ (fderiv ℝ E) (L y) (L u) (L v) := by
  let C := (ContinuousLinearMap.compL ℝ V V ℝ).flip L
  have h1 : ContDiffAt ℝ 1 E (L y) := hE.of_le (by simp)
  have he : fderiv ℝ (E ∘ L) =ᶠ[𝓝 y] C ∘ fderiv ℝ E ∘ L := by
    filter_upwards [L.continuous.continuousAt.eventually (h1.eventually (by simp))] with z hz
    exact ((hz.differentiableAt le_rfl).hasFDerivAt.comp z L.hasFDerivAt).fderiv
  have h2 : ContDiffAt ℝ ∞ (fderiv ℝ E) (L y) := hE.fderiv_right (by simp)
  have hd := C.hasFDerivAt.comp y (((h2.differentiableAt (by simp)).hasFDerivAt).comp y L.hasFDerivAt)
  rw [he.fderiv_eq, hd.fderiv]
  rfl

theorem actualNormalizedBaseOnSphere (x : Vec ι) (hx : OnSphere x) :
    actualNormalizedBase x=x := by
  simp [actualNormalizedBase,roundLength,show dot x x=1 from hx]

theorem actualNormalizedBaseSmoothAt (x : Vec ι) (hx : x≠0) :
    ContDiffAt ℝ ∞ actualNormalizedBase x := by
  have hdot : ContDiff ℝ ∞ (fun z : Vec ι=>dot z z) := by unfold dot;fun_prop
  have hr : ContDiffAt ℝ ∞ roundLength x :=
    hdot.contDiffAt.sqrt (ne_of_gt (roundDotSelfPositive x hx))
  exact (hr.inv (ne_of_gt (roundLengthPositive x hx))).smul contDiffAt_id

theorem actualRawProjectionNormal (x y : Vec ι) (hx : dot x x≠0) :
    dot x (tangentProjection x y)=0 := by
  have he : tangentProjection x y=y-(dot x y/dot x x) • x := by
    funext i;rfl
  rw [he,dotSubRight,dotSmulRight]
  field_simp [hx]
  ring

theorem actualRawProjectionSmoothAt (x y : Vec ι) (hx : dot x x≠0) :
    ContDiffAt ℝ ∞ (fun z : Vec ι×Vec ι=>tangentProjection z.1 z.2) (x,y) := by
  apply contDiffAt_pi.2
  intro i
  have hxy : ContDiff ℝ ∞ (fun z : Vec ι×Vec ι=>dot z.1 z.2) := by unfold dot;fun_prop
  have hxx : ContDiff ℝ ∞ (fun z : Vec ι×Vec ι=>dot z.1 z.1) := by unfold dot;fun_prop
  have hdiv := (hxy.contDiffAt (x:=(x,y))).div hxx.contDiffAt hx
  change ContDiffAt ℝ ∞ (fun z : Vec ι×Vec ι=>z.2 i-(dot z.1 z.2/dot z.1 z.1)*z.1 i) (x,y)
  exact (by fun_prop : ContDiffAt ℝ ∞ (fun z : Vec ι×Vec ι=>z.2 i) (x,y)).sub
    (hdiv.mul (by fun_prop))

def actualSpherePullbackExtension (F : SphereMetric ι) (D : SphereDiffeomorphism ι)
    (x y : Vec ι) : ℝ :=
  F.F (D.f (actualNormalizedBase x))
    (fderiv ℝ D.f (actualNormalizedBase x) (tangentProjection x y))

theorem actualSpherePullbackExtensionAtTangent
    (F : SphereMetric ι) (D : SphereDiffeomorphism ι) (x y : Vec ι)
    (hx : OnSphere x) (hy : Tangent x y) :
    actualSpherePullbackExtension F D x y=pullbackNorm F D x y := by
  unfold actualSpherePullbackExtension pullbackNorm
  rw [actualNormalizedBaseOnSphere x hx,normalProjectionFormula _ _ hx,
    show dot x y=0 from hy,zero_smul,sub_zero]

theorem actualSpherePullbackExtensionSmooth
    (F : SphereMetric ι) (D : SphereDiffeomorphism ι) :
    ContDiffOn ℝ ∞ (Function.uncurry (actualSpherePullbackExtension F D)) slitAmbient := by
  intro z hz
  let x := actualNormalizedBase z.1
  let y := tangentProjection z.1 z.2
  have hxne : z.1≠0 := by
    intro h
    have hh := hz.1
    rw [h] at hh
    simp [dot] at hh
  have hx : OnSphere x := normalizedRoundDirection z.1 hxne
  have hy : Tangent x y := by
    change dot ((roundLength z.1)⁻¹ • z.1) y=0
    rw [dotSmulLeft,actualRawProjectionNormal z.1 z.2 (ne_of_gt hz.1),mul_zero]
  have hyn : y≠0 := hz.2
  have hDy : Tangent (D.f x) (fderiv ℝ D.f x y) :=
    actualSphereDiffeomorphismDerivativeTangent D x y hx hy
  have hDne : fderiv ℝ D.f x y≠0 := by
    intro h
    have hh := actualSphereDiffeomorphismDerivativeLeftInverse D x y hx hy
    rw [h,map_zero] at hh
    exact hyn hh.symm
  have hX := (actualNormalizedBaseSmoothAt z.1 hxne).comp z contDiffAt_fst
  have hY := actualRawProjectionSmoothAt z.1 z.2 (ne_of_gt hz.1)
  have hBase := D.smoothF.contDiffAt.comp z hX
  have hVel := ((D.smoothF.fderiv_right (by simp)).contDiffAt.comp z hX).clm_apply hY
  have hF := F.smoothSlit.contDiffAt (slitAmbientOpen.mem_nhds
    (tangentSlitMember _ _ (D.intoSphere x hx) hDy hDne))
  exact (hF.comp z (hBase.prodMk hVel)).contDiffWithinAt

def actualSpherePullbackLinear (D : SphereDiffeomorphism ι) (x : Vec ι) (hx : OnSphere x) :
    Vec ι→L[ℝ]Vec ι :=
  (fderiv ℝ D.f x).comp ((tangentInclusionCLM x).comp (tangentProjectionLinear x hx).toContinuousLinearMap)

theorem actualSpherePullbackLinearAtTangent
    (D : SphereDiffeomorphism ι) (x y : Vec ι) (hx : OnSphere x) (hy : Tangent x y) :
    actualSpherePullbackLinear D x hx y=fderiv ℝ D.f x y := by
  change fderiv ℝ D.f x (tangentProjection x y)=_
  rw [normalProjectionFormula _ _ hx,show dot x y=0 from hy,zero_smul,sub_zero]

theorem actualSpherePullbackEnergyLinear
    (F : SphereMetric ι) (D : SphereDiffeomorphism ι) (x : Vec ι) (hx : OnSphere x) :
    energy (actualSpherePullbackExtension F D) x=
      (energy F.F (D.f x)) ∘ actualSpherePullbackLinear D x hx := by
  funext y
  unfold energy actualSpherePullbackExtension
  rw [actualNormalizedBaseOnSphere x hx]
  rfl

theorem actualSpherePullbackExtensionHessian
    (F : SphereMetric ι) (D : SphereDiffeomorphism ι) (x y u v : Vec ι)
    (hx : OnSphere x) (hy : Tangent x y) (hyn : y≠0)
    (hu : Tangent x u) (hv : Tangent x v) :
    fibreHessian (actualSpherePullbackExtension F D) x y u v=
      fibreHessian F.F (D.f x) (fderiv ℝ D.f x y) (fderiv ℝ D.f x u) (fderiv ℝ D.f x v) := by
  let L := actualSpherePullbackLinear D x hx
  let E := energy F.F (D.f x)
  have hLy : L y=fderiv ℝ D.f x y := actualSpherePullbackLinearAtTangent D x y hx hy
  have hLyt : Tangent (D.f x) (L y) := by
    rw [hLy];exact actualSphereDiffeomorphismDerivativeTangent D x y hx hy
  have hLyn : L y≠0 := by
    intro h
    have hh := actualSphereDiffeomorphismDerivativeLeftInverse D x y hx hy
    rw [←hLy,h,map_zero] at hh;exact hyn hh.symm
  have hE := fibreEnergyContDiffAt F (D.f x) (L y) (D.intoSphere x hx) hLyt hLyn
  have hEq := actualLinearPullbackHessian E L y u v hE
  have hLu : L u=fderiv ℝ D.f x u := actualSpherePullbackLinearAtTangent D x u hx hu
  have hLv : L v=fderiv ℝ D.f x v := actualSpherePullbackLinearAtTangent D x v hx hv
  rw [hLy,hLu,hLv] at hEq
  unfold fibreHessian
  rw [actualSpherePullbackEnergyLinear F D x hx]
  exact hEq

def actualSpherePullbackMetric (F : SphereMetric ι) (D : SphereDiffeomorphism ι) : SphereMetric ι where
  F := actualSpherePullbackExtension F D
  smoothSlit := actualSpherePullbackExtensionSmooth F D
  zero := by
    intro x hx
    rw [actualSpherePullbackExtensionAtTangent F D x 0 hx (by simp [Tangent,dot])]
    unfold pullbackNorm
    rw [map_zero,F.zero _ (D.intoSphere x hx)]
  positive := by
    intro x y hx hy hyn
    rw [actualSpherePullbackExtensionAtTangent F D x y hx hy]
    apply F.positive _ _ (D.intoSphere x hx) (actualSphereDiffeomorphismDerivativeTangent D x y hx hy)
    intro h
    have hh := actualSphereDiffeomorphismDerivativeLeftInverse D x y hx hy
    rw [h,map_zero] at hh;exact hyn hh.symm
  posHomogeneous := by
    intro x y a hx hy ha
    rw [actualSpherePullbackExtensionAtTangent F D x (a • y) hx (tangentScaled x y a hy),
      actualSpherePullbackExtensionAtTangent F D x y hx hy]
    unfold pullbackNorm
    rw [map_smul,F.posHomogeneous _ _ _ (D.intoSphere x hx)
      (actualSphereDiffeomorphismDerivativeTangent D x y hx hy) ha]
  strongConvex := by
    intro x y u hx hy hyn hu hun
    rw [actualSpherePullbackExtensionHessian F D x y u u hx hy hyn hu hu]
    apply F.strongConvex _ _ _ (D.intoSphere x hx)
      (actualSphereDiffeomorphismDerivativeTangent D x y hx hy) _
      (actualSphereDiffeomorphismDerivativeTangent D x u hx hu)
    · intro h
      have hh := actualSphereDiffeomorphismDerivativeLeftInverse D x u hx hu
      rw [h,map_zero] at hh;exact hun hh.symm
    · intro h
      have hh := actualSphereDiffeomorphismDerivativeLeftInverse D x y hx hy
      rw [h,map_zero] at hh;exact hyn hh.symm

theorem actualSpherePullbackMetricSupport (F : SphereMetric ι) (D : SphereDiffeomorphism ι)
    (x p : Vec ι) (hx : OnSphere x) :
    support (actualSpherePullbackMetric F D).F x p=support (pullbackNorm F D) x p := by
  unfold support
  congr 1
  ext a
  constructor <;> rintro ⟨y,hy,hF,he⟩ <;> refine ⟨y,hy,?_,he⟩
  · rwa [←actualSpherePullbackExtensionAtTangent F D x y hx hy]
  · change actualSpherePullbackExtension F D x y ≤ 1; rwa [actualSpherePullbackExtensionAtTangent F D x y hx hy]

end
end HomogeneousRanders
