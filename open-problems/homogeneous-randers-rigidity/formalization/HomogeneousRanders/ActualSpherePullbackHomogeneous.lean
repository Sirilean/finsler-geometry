import HomogeneousRanders.ActualSphereMetricTransport

/-! An arbitrary sphere pullback is homogeneous precisely when
the original metric is homogeneous. Conjugate the true isometries
by the two actual diffeomorphisms; the derivative chain rule
makes this a metric identity, not an assumed group action. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
variable {ι : Type*} [Fintype ι]

def actualSphereDiffeomorphismComp (B A : SphereDiffeomorphism ι) : SphereDiffeomorphism ι where
  f := B.f ∘ A.f
  inv := A.inv ∘ B.inv
  smoothF := B.smoothF.comp A.smoothF
  smoothInv := A.smoothInv.comp B.smoothInv
  intoSphere := fun x hx=>B.intoSphere _ (A.intoSphere x hx)
  invIntoSphere := fun x hx=>A.invIntoSphere _ (B.invIntoSphere x hx)
  leftInverse := by
    intro x hx
    change A.inv (B.inv (B.f (A.f x)))=x
    rw [B.leftInverse _ (A.intoSphere x hx),A.leftInverse x hx]
  rightInverse := by
    intro x hx
    change B.f (A.f (A.inv (B.inv x)))=x
    rw [A.rightInverse _ (B.invIntoSphere x hx),B.rightInverse x hx]

theorem actualSphereDiffeomorphismCompDerivative
    (B A : SphereDiffeomorphism ι) (x u : Vec ι) :
    fderiv ℝ (actualSphereDiffeomorphismComp B A).f x u=
      fderiv ℝ B.f (A.f x) (fderiv ℝ A.f x u) := by
  have hA := (A.smoothF.differentiable (by simp) x).hasFDerivAt
  have hB := (B.smoothF.differentiable (by simp) (A.f x)).hasFDerivAt
  exact congrArg (fun L : Vec ι→L[ℝ]Vec ι=>L u) (hB.comp x hA).fderiv

theorem actualMetricBetweenComp (G F H : SphereMetric ι)
    (A B : SphereDiffeomorphism ι)
    (hA : ActualMetricIsometryBetween G F A)
    (hB : ActualMetricIsometryBetween F H B) :
    ActualMetricIsometryBetween G H (actualSphereDiffeomorphismComp B A) := by
  intro x u hx hu
  rw [actualSphereDiffeomorphismCompDerivative]
  change H.F (B.f (A.f x)) (fderiv ℝ B.f (A.f x) (fderiv ℝ A.f x u))=G.F x u
  rw [hB (A.f x) (fderiv ℝ A.f x u) (A.intoSphere x hx)
    (actualSphereDiffeomorphismDerivativeTangent A x u hx hu)]
  exact hA x u hx hu

theorem actualMetricBetweenHomogeneous (G F : SphereMetric ι)
    (D : SphereDiffeomorphism ι) (hD : ActualMetricIsometryBetween G F D) :
    Homogeneous G→Homogeneous F := by
  intro hG x y hx hy
  let I := actualSphereDiffeomorphismInverse D
  have hI := actualMetricBetweenInverse G F D hD
  obtain ⟨A,hA,hxy⟩ := hG (D.inv x) (D.inv y) (D.invIntoSphere x hx) (D.invIntoSphere y hy)
  let B := actualSphereDiffeomorphismComp D (actualSphereDiffeomorphismComp A I)
  have hB := actualMetricBetweenComp F G F (actualSphereDiffeomorphismComp A I) D
    (actualMetricBetweenComp F G G I A hI hA) hD
  refine ⟨B,hB,?_⟩
  change D.f (A.f (D.inv x))=y
  rw [hxy,D.rightInverse y hy]

theorem actualPullbackHomogeneousIff (F : SphereMetric ι) (D : SphereDiffeomorphism ι) :
    Homogeneous (actualSpherePullbackMetric F D)↔Homogeneous F :=
  ⟨actualMetricBetweenHomogeneous _ _ D (actualPullbackMetricIsometry F D),
    actualMetricBetweenHomogeneous _ _ (actualSphereDiffeomorphismInverse D)
      (actualMetricBetweenInverse _ _ D (actualPullbackMetricIsometry F D))⟩

end
end HomogeneousRanders
