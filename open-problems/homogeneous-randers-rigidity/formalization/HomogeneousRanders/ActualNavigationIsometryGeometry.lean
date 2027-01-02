import HomogeneousRanders.ActualNavigationUnitBall
import HomogeneousRanders.ActualNormalBaseVariation

/-! Recover the round metric and wind intrinsically from a
navigation Finsler metric. A true sphere diffeomorphism has
an invertible derivative between the actual tangent spaces,
as proved by differentiating normalized real sphere curves.
An F-isometry maps the actual translated balls: uniqueness
of their centers follows from the explicit reflection of an
antipodal unit vector in the translated center. Consequently
the derivative preserves the true wind and the actual round
inner product. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set Function

theorem actualRoundLengthNeg {ι : Type*} [Fintype ι] (v : Vec ι) :
    roundLength (-v)=roundLength v := by unfold roundLength;simp [dot]

/-- A real sphere curve through x with any prescribed tangent
derivative, including zero. -/
def actualNavigationTangentCurve {ι : Type*} [Fintype ι]
    (x u : Vec ι) (t : ℝ) : Vec ι :=
  (roundLength (x+t•u))⁻¹ • (x+t•u)

theorem actualNavigationTangentCurveSpec {ι : Type*} [Fintype ι]
    (x u : Vec ι) (hx : OnSphere x) (hu : Tangent x u) :
    actualNavigationTangentCurve x u 0=x ∧
    HasDerivAt (actualNavigationTangentCurve x u) u 0 ∧
    ∀ t,OnSphere (actualNavigationTangentCurve x u t) := by
  let X := actualNavigationTangentCurve x u
  have hx1 : dot x x=1 := hx
  have hxu : dot x u=0 := hu
  have hX0 : X 0=x := by simp [X,actualNavigationTangentCurve,roundLength,hx1]
  have hlin := affineHasDerivAt x u 0
  have hdot := dotCurveDerivativeActual (fun s=>x+s • u) (fun s=>x+s • u) 0 u u hlin hlin
  have hdot' : HasDerivAt (fun s : ℝ=>dot (x+s • u) (x+s • u)) 0 0 := by
    simpa [hxu,dotComm u x] using hdot
  have hr : HasDerivAt (fun s : ℝ=>roundLength (x+s • u)) 0 0 := by
    unfold roundLength
    simpa [hx1] using hdot'.sqrt (by simp [hx1])
  have hX : HasDerivAt X u 0 := by
    simpa [X,actualNavigationTangentCurve,roundLength,hx1] using
      (hr.inv (by simp [roundLength,hx1])).smul hlin
  refine ⟨hX0,hX,?_⟩
  intro t
  have hne : x+t • u≠0 := by
    intro h
    have h' := congrArg (dot x) h
    rw [dotAddRight,dotSmulRight,hx1,hxu,mul_zero,add_zero] at h'
    simp [dot] at h'
  exact normalizedRoundDirection (x+t • u) hne


theorem actualSphereDiffeomorphismDerivativeTangent {ι : Type*} [Fintype ι]
    (D : SphereDiffeomorphism ι) (x u : Vec ι) (hx : OnSphere x) (hu : Tangent x u) :
    Tangent (D.f x) (fderiv ℝ D.f x u) := by
  let γ := actualNavigationTangentCurve x u
  obtain ⟨h0,hd,hγ⟩ := actualNavigationTangentCurveSpec x u hx hu
  have hD := (D.smoothF.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hd
  have hD' : HasDerivAt (fun t=>D.f (γ t)) (fderiv ℝ D.f x u) 0 := by simpa [γ,h0] using hD
  have hdot := dotCurveDerivativeActual (fun t=>D.f (γ t)) (fun t=>D.f (γ t)) 0 _ _ hD' hD'
  have he : (fun t=>dot (D.f (γ t)) (D.f (γ t)))=(fun _=>(1:ℝ)) :=
    funext (fun t=>D.intoSphere _ (hγ t))
  rw [he] at hdot
  have hh := hdot.unique (hasDerivAt_const (0:ℝ) (1:ℝ))
  change dot (D.f x) (fderiv ℝ D.f x u)=0
  simp [γ,h0,dotComm (fderiv ℝ D.f x u) (D.f x)] at hh
  linarith

def actualSphereDiffeomorphismInverse {ι : Type*} [Fintype ι]
    (D : SphereDiffeomorphism ι) : SphereDiffeomorphism ι where
  f := D.inv
  inv := D.f
  smoothF := D.smoothInv
  smoothInv := D.smoothF
  intoSphere := D.invIntoSphere
  invIntoSphere := D.intoSphere
  leftInverse := D.rightInverse
  rightInverse := D.leftInverse

theorem actualSphereDiffeomorphismDerivativeLeftInverse {ι : Type*} [Fintype ι]
    (D : SphereDiffeomorphism ι) (x u : Vec ι) (hx : OnSphere x) (hu : Tangent x u) :
    fderiv ℝ D.inv (D.f x) (fderiv ℝ D.f x u)=u := by
  let γ := actualNavigationTangentCurve x u
  obtain ⟨h0,hd,hγ⟩ := actualNavigationTangentCurveSpec x u hx hu
  have hD := (D.smoothF.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hd
  have hInv := (D.smoothInv.differentiable (by simp) (D.f (γ 0))).hasFDerivAt.comp_hasDerivAt 0 hD
  have he : (fun t=>D.inv (D.f (γ t)))=γ := funext (fun t=>D.leftInverse _ (hγ t))
  unfold Function.comp at hInv
  rw [he] at hInv
  have hh := hInv.unique hd
  simpa [γ,h0] using hh

theorem actualSphereDiffeomorphismDerivativeRightInverse {ι : Type*} [Fintype ι]
    (D : SphereDiffeomorphism ι) (x u : Vec ι) (hx : OnSphere x) (hu : Tangent (D.f x) u) :
    fderiv ℝ D.f x (fderiv ℝ D.inv (D.f x) u)=u := by
  have h := actualSphereDiffeomorphismDerivativeLeftInverse
    (actualSphereDiffeomorphismInverse D) (D.f x) u (D.intoSphere x hx) hu
  change fderiv ℝ D.f (D.inv (D.f x)) (fderiv ℝ D.inv (D.f x) u)=u at h
  rwa [D.leftInverse x hx] at h

/-- The actual tangent inverse—not an artificial global inverse
of the ambient extension—preserves the Finsler gauge at the
corresponding sphere point. -/
theorem actualSphereMetricInverseDerivative {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (D : SphereDiffeomorphism ι) (hD : MetricIsometry F D)
    (x u : Vec ι) (hx : OnSphere x) (hu : Tangent (D.f x) u) :
    F.F x (fderiv ℝ D.inv (D.f x) u)=F.F (D.f x) u := by
  have htan := actualSphereDiffeomorphismDerivativeTangent
    (actualSphereDiffeomorphismInverse D) (D.f x) u (D.intoSphere x hx) hu
  change Tangent (D.inv (D.f x)) (fderiv ℝ D.inv (D.f x) u) at htan
  rw [D.leftInverse x hx] at htan
  have h := hD x (fderiv ℝ D.inv (D.f x) u) hx htan
  rw [actualSphereDiffeomorphismDerivativeRightInverse D x u hx hu] at h
  exact h.symm

/-- The ball determines its wind center intrinsically and an
isometry carries it to the actual wind at the image point. -/
theorem actualNavigationIsometryPreservesWind {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (D : SphereDiffeomorphism ι) (hD : MetricIsometry F D)
    (x w z : Vec ι) (hx : OnSphere x) (hw : Tangent x w) (hz : Tangent (D.f x) z)
    (Hx : ∀ p,Tangent x p→support F.F x p=roundLength p+dot p w)
    (Hz : ∀ p,Tangent (D.f x) p→support F.F (D.f x) p=roundLength p+dot p z) :
    fderiv ℝ D.f x w=z := by
  let A := fderiv ℝ D.f x
  let B := fderiv ℝ D.inv (D.f x)
  let c := A w-z
  have hc : Tangent (D.f x) c := by
    change dot (D.f x) (A w-z)=0
    rw [dotSubRight,show dot (D.f x) (A w)=0 from actualSphereDiffeomorphismDerivativeTangent D x w hx hw,
      show dot (D.f x) z=0 from hz,sub_zero]
  have hreflect (v : Vec ι) (hv : Tangent (D.f x) v) (hv1 : roundLength v≤1) :
      roundLength (2 • c-v)≤1 := by
    let y := B (z+v)
    have hzv : Tangent (D.f x) (z+v) := by
      change dot (D.f x) (z+v)=0
      rw [dotAddRight,show dot (D.f x) z=0 from hz,show dot (D.f x) v=0 from hv,add_zero]
    have hyt := actualSphereDiffeomorphismDerivativeTangent
      (actualSphereDiffeomorphismInverse D) (D.f x) (z+v) (D.intoSphere x hx) hzv
    change Tangent (D.inv (D.f x)) y at hyt
    rw [D.leftInverse x hx] at hyt
    have hyA : A y=z+v := actualSphereDiffeomorphismDerivativeRightInverse D x (z+v) hx hzv
    have hFz : F.F (D.f x) (z+v)≤1 := by
      apply (actualNavigationUnitBallIff F (D.f x) z (D.intoSphere x hx) hz Hz (z+v) hzv).2
      have he : z+v-z=v := by abel
      rwa [he]
    have hyF : F.F x y≤1 := by
      change F.F x (fderiv ℝ D.inv (D.f x) (z+v))≤1
      rwa [actualSphereMetricInverseDerivative F D hD x (z+v) hx hzv]
    have hyball := (actualNavigationUnitBallIff F x w hx hw Hx y hyt).1 hyF
    let y' := (2:ℝ) • w-y
    have hy't : Tangent x y' := by
      change dot x ((2:ℝ) • w-y)=0
      rw [dotSubRight,dotSmulRight,show dot x w=0 from hw,show dot x y=0 from hyt]
      ring
    have hy'F : F.F x y'≤1 := by
      apply (actualNavigationUnitBallIff F x w hx hw Hx y' hy't).2
      have he : y'-w= -(y-w) := by dsimp [y'];rw [two_smul];abel
      rw [he,actualRoundLengthNeg]
      exact hyball
    have htargetF : F.F (D.f x) (A y')≤1 := by
      change F.F (D.f x) (fderiv ℝ D.f x y')≤1
      rwa [hD x y' hx hy't]
    have htargetball := (actualNavigationUnitBallIff F (D.f x) z
      (D.intoSphere x hx) hz Hz (A y') (actualSphereDiffeomorphismDerivativeTangent D x y' hx hy't)).1 htargetF
    have he : A y'-z=2 • c-v := by dsimp [y',c];rw [map_sub,map_smul,two_smul,hyA];abel
    rwa [he] at htargetball
  by_contra hne
  have hcn : c≠0 := sub_ne_zero.mpr hne
  let r := roundLength c
  have hr : 0<r := roundLengthPositive c hcn
  let v := -(r⁻¹ • c)
  have hv : Tangent (D.f x) v := by
    change dot (D.f x) (-(r⁻¹ • c))=0
    rw [←neg_one_smul ℝ (r⁻¹ • c),dotSmulRight,dotSmulRight,show dot (D.f x) c=0 from hc]
    ring
  have hv1 : roundLength v≤1 := by
    dsimp [v];rw [actualRoundLengthNeg,actualRoundLengthPositiveScale c _ (inv_nonneg.mpr hr.le)]
    change r⁻¹*r≤1
    rw [inv_mul_cancel₀ hr.ne']
  have h := hreflect v hv hv1
  have he : 2 • c-v=(2+r⁻¹) • c := by dsimp [v];rw [sub_neg_eq_add,add_smul,two_smul,two_smul]
  rw [he,actualRoundLengthPositiveScale c _ (by positivity)] at h
  change (2+r⁻¹)*r≤1 at h
  have hh : (2+r⁻¹)*r=2*r+1 := by rw [add_mul,inv_mul_cancel₀ hr.ne']
  rw [hh] at h
  linarith

/-- Removing the uniquely determined wind center from the actual
unit balls gives preservation of every round tangent length. -/
theorem actualNavigationIsometryPreservesRoundNorm {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (D : SphereDiffeomorphism ι) (hD : MetricIsometry F D)
    (x w z : Vec ι) (hx : OnSphere x) (hw : Tangent x w) (hz : Tangent (D.f x) z)
    (Hx : ∀ p,Tangent x p→support F.F x p=roundLength p+dot p w)
    (Hz : ∀ p,Tangent (D.f x) p→support F.F (D.f x) p=roundLength p+dot p z)
    (u : Vec ι) (hu : Tangent x u) :
    roundLength (fderiv ℝ D.f x u)=roundLength u := by
  let A := fderiv ℝ D.f x
  let B := fderiv ℝ D.inv (D.f x)
  have hAw : A w=z := actualNavigationIsometryPreservesWind F D hD x w z hx hw hz Hx Hz
  have htest (v : Vec ι) (hv : Tangent x v) : roundLength (A v)≤1 ↔roundLength v≤1 := by
    have hsum : Tangent x (w+v) := by
      change dot x (w+v)=0;rw [dotAddRight,show dot x w=0 from hw,show dot x v=0 from hv,add_zero]
    have ht := actualSphereDiffeomorphismDerivativeTangent D x (w+v) hx hsum
    change Tangent (D.f x) (A (w+v)) at ht
    have hF := hD x (w+v) hx hsum
    change F.F (D.f x) (A (w+v))=F.F x (w+v) at hF
    have he : A (w+v)-z=A v := by rw [map_add,hAw];abel
    have he' : w+v-w=v := by abel
    rw [←he,←actualNavigationUnitBallIff F (D.f x) z (D.intoSphere x hx) hz Hz
      (A (w+v)) ht,hF,actualNavigationUnitBallIff F x w hx hw Hx (w+v) hsum,he']
  by_cases hzero : u=0
  · simp [hzero,roundLength,dot]
  · let r := roundLength u
    let s := roundLength (A u)
    have hr : 0<r := roundLengthPositive u hzero
    have hAne : A u≠0 := by
      intro h
      have hi := actualSphereDiffeomorphismDerivativeLeftInverse D x u hx hu
      change B (A u)=u at hi
      rw [h,map_zero] at hi
      exact hzero hi.symm
    have hs : 0<s := roundLengthPositive (A u) hAne
    have h1 : s≤r := by
      have hunit : roundLength (r⁻¹ • u)≤1 := by
        rw [actualRoundLengthPositiveScale u _ (inv_nonneg.mpr hr.le)]
        change r⁻¹*r≤1
        rw [inv_mul_cancel₀ hr.ne']
      have h := (htest _ (tangentScaled _ _ _ hu)).2 hunit
      rw [map_smul,actualRoundLengthPositiveScale (A u) _ (inv_nonneg.mpr hr.le)] at h
      change r⁻¹*s≤1 at h
      have h' := mul_le_mul_of_nonneg_left h hr.le
      rwa [←mul_assoc,mul_inv_cancel₀ hr.ne',one_mul,mul_one] at h'
    have h2 : r≤s := by
      have hunit : roundLength (A (s⁻¹ • u))≤1 := by
        rw [map_smul,actualRoundLengthPositiveScale (A u) _ (inv_nonneg.mpr hs.le)]
        change s⁻¹*s≤1
        rw [inv_mul_cancel₀ hs.ne']
      have h := (htest _ (tangentScaled _ _ _ hu)).1 hunit
      rw [actualRoundLengthPositiveScale u _ (inv_nonneg.mpr hs.le)] at h
      change s⁻¹*r≤1 at h
      have h' := mul_le_mul_of_nonneg_left h hs.le
      rwa [←mul_assoc,mul_inv_cancel₀ hs.ne',one_mul,mul_one] at h'
    exact le_antisymm h1 h2

theorem actualNavigationIsometryPreservesRoundDot {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (D : SphereDiffeomorphism ι) (hD : MetricIsometry F D)
    (x w z : Vec ι) (hx : OnSphere x) (hw : Tangent x w) (hz : Tangent (D.f x) z)
    (Hx : ∀ p,Tangent x p→support F.F x p=roundLength p+dot p w)
    (Hz : ∀ p,Tangent (D.f x) p→support F.F (D.f x) p=roundLength p+dot p z)
    (u v : Vec ι) (hu : Tangent x u) (hv : Tangent x v) :
    dot (fderiv ℝ D.f x u) (fderiv ℝ D.f x v)=dot u v := by
  let A := fderiv ℝ D.f x
  have huv : Tangent x (u+v) := by
    change dot x (u+v)=0;rw [dotAddRight,show dot x u=0 from hu,show dot x v=0 from hv,add_zero]
  have h1 := congrArg (fun t : ℝ=>t^2) (actualNavigationIsometryPreservesRoundNorm F D hD x w z hx hw hz Hx Hz u hu)
  have h2 := congrArg (fun t : ℝ=>t^2) (actualNavigationIsometryPreservesRoundNorm F D hD x w z hx hw hz Hx Hz v hv)
  have h3 := congrArg (fun t : ℝ=>t^2) (actualNavigationIsometryPreservesRoundNorm F D hD x w z hx hw hz Hx Hz (u+v) huv)
  simp only [actualRoundLengthSquare] at h1 h2 h3
  change dot (A (u+v)) (A (u+v))=dot (u+v) (u+v) at h3
  rw [map_add,dotAddLeft,dotAddRight,dotAddRight,dotAddLeft,dotAddRight,dotAddRight,
    dotComm (A v) (A u),dotComm v u] at h3
  change dot (A u) (A v)=dot u v
  linarith

end
end HomogeneousRanders
