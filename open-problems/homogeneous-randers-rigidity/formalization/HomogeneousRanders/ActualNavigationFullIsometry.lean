import HomogeneousRanders.ActualRoundIsometryLinear

/-! Exact full isometry centralizer of the original translated-ball
navigation metric. Recover the wind center and the round tangent
metric, then use the actual round-geodesic linear recovery.
The derivative of a sphere restriction is justified only on true
tangent directions by normalized sphere curves. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators
variable {m : ℕ}

theorem actualSphereMatrixDerivative
    (D : SphereDiffeomorphism (Fin m)) (U : Matrix (Fin m) (Fin m) ℝ)
    (hU : ∀ x,OnSphere x→D.f x=ambientAct U x)
    (x u : Vec (Fin m)) (hx : OnSphere x) (hu : Tangent x u) :
    fderiv ℝ D.f x u=ambientAct U u := by
  let c := actualNavigationTangentCurve x u
  obtain ⟨hc0,hcd,hcS⟩ := actualNavigationTangentCurveSpec x u hx hu
  have hD : HasFDerivAt D.f (fderiv ℝ D.f x) (c 0) := by
    unfold c;rw [hc0];exact (D.smoothF.differentiable (by simp) x).hasFDerivAt
  let M := (navigationWindLinear U).toContinuousLinearMap
  have hd := hD.comp_hasDerivAt 0 hcd
  have hm := M.hasFDerivAt.comp_hasDerivAt 0 hcd
  have he : (fun t=>D.f (c t))=(fun t=>M (c t)) :=
    funext (fun t=>hU (c t) (hcS t))
  change HasDerivAt (fun t => D.f (c t)) (fderiv ℝ D.f x u) 0 at hd
  rw [he] at hd
  exact hd.unique hm

theorem actualNavigationOriginalRoundIsometry
    (F : SphereMetric (Fin m)) (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : Skew A) (hNav : NavigationSupport F.F A)
    (D : SphereDiffeomorphism (Fin m)) (hD : MetricIsometry F D) :
    MetricIsometry (actualRoundSphereMetric m) D := by
  intro x y hx hy
  change roundLength (fderiv ℝ D.f x y)=roundLength y
  exact actualNavigationIsometryPreservesRoundNorm F D hD x
    (ambientAct A x) (ambientAct A (D.f x)) hx
    (actualNavigationWindTangent A hA x) (actualNavigationWindTangent A hA (D.f x))
    (fun p hp=>hNav x p hx hp) (fun p hp=>hNav (D.f x) p (D.intoSphere x hx) hp) y hy

theorem actualNavigationFullIsometryCentralizer : FullIsometryCentralizerGoal := by
  intro n hn F A b hA hb hb0 hb1 hNav D
  constructor
  · intro hD
    have hRound := actualNavigationOriginalRoundIsometry F A hA hNav D hD
    let U := actualSphereImageMatrix D
    have hU := actualSphereImageMatrixOrthogonal (by omega : 1≤n) D hRound
    have hrep : ∀ x,OnSphere x→D.f x=ambientAct U x :=
      fun x hx=>actualSphereImageMatrixRepresents (by omega : 1≤n) D hRound x hx
    have hwind : ∀ x,OnSphere x→ambientAct U (ambientAct A x)=ambientAct A (ambientAct U x) := by
      intro x hx
      have h := actualNavigationIsometryPreservesWind F D hD x
        (ambientAct A x) (ambientAct A (D.f x)) hx
        (actualNavigationWindTangent A hA x) (actualNavigationWindTangent A hA (D.f x))
        (fun p hp=>hNav x p hx hp) (fun p hp=>hNav (D.f x) p (D.intoSphere x hx) hp)
      rw [actualSphereMatrixDerivative D U hrep x (ambientAct A x) hx
        (actualNavigationWindTangent A hA x),hrep x hx] at h
      exact h
    have hcomm : U*A=A*U := by
      ext i j
      have h := congrFun (hwind (localBasis j) (actualCoordinateBasisSphere j)) i
      change matrixAct U (matrixAct A (localBasis j)) i=
        matrixAct A (matrixAct U (localBasis j)) i at h
      rw [←matrixActMulActual,←matrixActMulActual] at h
      simpa [matrixAct,localBasis,mul_ite] using h
    exact ⟨U,hU,hcomm,hrep⟩
  · rintro ⟨U,hU,hcomm,hrep⟩
    intro x y hx hy
    rw [hrep x hx,actualSphereMatrixDerivative D U hrep x y hx hy]
    let R := navigationWindLinear U
    have hR := actualOrthogonalMatrixDot U hU
    have hRc (u : Vec (Fin (n+1))) : R (ambientAct A u)=ambientAct A (R u) := by
      change matrixAct U (matrixAct A u)=matrixAct A (matrixAct U u)
      rw [←matrixActMulActual,←matrixActMulActual,hcomm]
    exact actualNavigationNormLinearInvariant F A hNav R hR hRc x y hx hy

end
end HomogeneousRanders
