import HomogeneousRanders.ActualNormalizedNavigationCWCentralizer

/-! Correct arbitrary-coordinate version. Centralizer elements
are genuine sphere diffeomorphisms, not matrices in arbitrary
nonlinear coordinates. The normalized matrix criterion transfers
through an actual pullback model. A finite free properly
discontinuous deck action is a special case; this theorem is
the algebraic isometry/centralizer criterion, not a claim that
arbitrary matrix subgroups are deck groups. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Set
variable {n : ℕ}

def SphereDiffeomorphicCentralizerTransitive (F : SphereMetric (Fin (n+1)))
    (Γ : Set (CWMatrix n)) : Prop :=
  ∀ x y,OnSphere x→OnSphere y→∃ D : SphereDiffeomorphism (Fin (n+1)),
    MetricIsometry F D ∧ D.f x=y ∧
      ∀ U∈Γ,∀ z,OnSphere z→D.f (ambientAct U z)=ambientAct U (D.f z)

def actualMatrixSphereDiffeomorphism (U : CWMatrix n) (hU : Orthogonal U) :
    SphereDiffeomorphism (Fin (n+1)) :=
  navigationLinearDiffeomorphism (navigationWindLinear U) (actualOrthogonalMatrixDot U hU)

theorem actualMatrixSphereDiffeomorphismIsometry (F : SphereMetric (Fin (n+1)))
    (U : CWMatrix n) (hU : Orthogonal U)
    (hIso : ∀ x y,OnSphere x→Tangent x y→F.F (ambientAct U x) (ambientAct U y)=F.F x y) :
    MetricIsometry F (actualMatrixSphereDiffeomorphism U hU) := by
  let D := actualMatrixSphereDiffeomorphism U hU
  have hrep : ∀ x,OnSphere x→D.f x=ambientAct U x := fun _ _=>rfl
  intro x y hx hy
  rw [hrep x hx,actualSphereMatrixDerivative D U hrep x y hx hy]
  exact hIso x y hx hy

theorem actualDiffeomorphicCentralizerCW (F : SphereMetric (Fin (n+1)))
    (Γ : Set (CWMatrix n)) (hΓ : MatrixSubgroup Γ)
    (hC : SphereDiffeomorphicCentralizerTransitive F Γ) :
    ∀ U∈Γ,MatrixCW F U := by
  intro U hU
  let x := cwBase n
  have hx : OnSphere x := cwBaseUnit n
  refine ⟨forwardDistance F x (ambientAct U x),?_⟩
  intro y hy
  obtain ⟨D,hD,hDy,hcomm⟩ := hC x y hx hy
  have hUx : OnSphere (ambientAct U x) :=
    (actualOrthogonalMatrixDot U (hΓ.2.1 U hU) x x).trans hx
  have h := actualMetricBetweenForwardDistance F F D hD x (ambientAct U x) hx hUx
  rw [hcomm U hU x hx,hDy] at h
  exact h

def actualConjugateMatrixGroup (D : SphereDiffeomorphism (Fin (n+1)))
    (Γ : Set (CWMatrix n)) : Set (CWMatrix n) :=
  {U | Orthogonal U ∧ ∃ V∈Γ,∀ x,OnSphere x→
    D.f (ambientAct U x)=ambientAct V (D.f x)}

theorem actualConjugateMatrixGroupSubgroup (D : SphereDiffeomorphism (Fin (n+1)))
    (Γ : Set (CWMatrix n)) (hΓ : MatrixSubgroup Γ) :
    MatrixSubgroup (actualConjugateMatrixGroup D Γ) := by
  let Λ := actualConjugateMatrixGroup D Γ
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨by simp [Orthogonal],1,hΓ.1,?_⟩
    intro x hx
    change D.f (matrixAct 1 x)=matrixAct 1 (D.f x)
    rw [matrixActOne,matrixActOne]
  · exact fun U hU=>hU.1
  · intro U hU
    obtain ⟨hUO,V,hV,hrep⟩ := hU
    have hVO := hΓ.2.1 V hV
    refine ⟨?_,V.transpose,hΓ.2.2.1 V hV,?_⟩
    · unfold Orthogonal
      rw [Matrix.transpose_transpose];exact ⟨hUO.2,hUO.1⟩
    · intro x hx
      have hUtO : Orthogonal U.transpose := by
        unfold Orthogonal;rw [Matrix.transpose_transpose];exact ⟨hUO.2,hUO.1⟩
      have hx' : OnSphere (ambientAct U.transpose x) :=
        (actualOrthogonalMatrixDot U.transpose hUtO x x).trans hx
      have h := hrep (ambientAct U.transpose x) hx'
      change D.f (matrixAct U (matrixAct U.transpose x))=
        matrixAct V (D.f (matrixAct U.transpose x)) at h
      rw [←matrixActMulActual,hUO.2,matrixActOne] at h
      change D.f (matrixAct U.transpose x)=matrixAct V.transpose (D.f x)
      rw [h,←matrixActMulActual,hVO.1,matrixActOne]
  · intro U hU W hW
    obtain ⟨hUO,V,hV,hrep⟩ := hU
    obtain ⟨hWO,Z,hZ,hrep'⟩ := hW
    have hOW : Orthogonal (U*W) := by
      unfold Orthogonal
      rw [Matrix.transpose_mul]
      constructor
      · rw [Matrix.mul_assoc,←Matrix.mul_assoc U.transpose U W,hUO.1,one_mul,hWO.1]
      · rw [Matrix.mul_assoc,←Matrix.mul_assoc W W.transpose U.transpose,hWO.2,one_mul,hUO.2]
    refine ⟨hOW,V*Z,hΓ.2.2.2 V hV Z hZ,?_⟩
    intro x hx
    have hx' : OnSphere (ambientAct W x) := (actualOrthogonalMatrixDot W hWO x x).trans hx
    change D.f (matrixAct (U*W) x)=matrixAct (V*Z) (D.f x)
    rw [matrixActMulActual,matrixActMulActual]
    calc
      D.f (matrixAct U (matrixAct W x)) =
          matrixAct V (D.f (matrixAct W x)) := hrep _ hx'
      _ = matrixAct V (matrixAct Z (D.f x)) :=
        congrArg (matrixAct V) (hrep' x hx)

set_option linter.unusedVariables false in
theorem actualConjugateMatrixTangentDerivative (D : SphereDiffeomorphism (Fin (n+1)))
    (U V : CWMatrix n) (hU : Orthogonal U)
    (hrep : ∀ x,OnSphere x→D.f (ambientAct U x)=ambientAct V (D.f x))
    (x y : Vec (Fin (n+1))) (hx : OnSphere x) (hy : Tangent x y) :
    fderiv ℝ D.f (ambientAct U x) (ambientAct U y)=ambientAct V (fderiv ℝ D.f x y) := by
  let c := actualNavigationTangentCurve x y
  obtain ⟨hc0,hcd,hcS⟩ := actualNavigationTangentCurveSpec x y hx hy
  let L := (navigationWindLinear U).toContinuousLinearMap
  let M := (navigationWindLinear V).toContinuousLinearMap
  have hDc := (D.smoothF.differentiable (by simp) (L (c 0))).hasFDerivAt.comp_hasDerivAt
    0 (L.hasFDerivAt.comp_hasDerivAt 0 hcd)
  have hVc := M.hasFDerivAt.comp_hasDerivAt 0
    ((D.smoothF.differentiable (by simp) (c 0)).hasFDerivAt.comp_hasDerivAt 0 hcd)
  have he : (fun t=>D.f (L (c t)))=(fun t=>M (D.f (c t))) := funext (fun t=>hrep (c t) (hcS t))
  change HasDerivAt (fun t=>D.f (L (c t))) ((fderiv ℝ D.f (L (c 0))) (L y)) 0 at hDc
  change HasDerivAt (fun t=>M (D.f (c t))) (M ((fderiv ℝ D.f (c 0)) y)) 0 at hVc
  rw [he] at hDc
  have hh := hDc.unique hVc
  have hc0' : c 0 = x := hc0
  change (fderiv ℝ D.f (L (c 0))) (L y)=M ((fderiv ℝ D.f (c 0)) y) at hh
  rw [hc0'] at hh
  exact hh

theorem actualConjugateMatrixGroupIsometric (F : SphereMetric (Fin (n+1)))
    (D : SphereDiffeomorphism (Fin (n+1))) (Γ : Set (CWMatrix n))
    (hIso : MatrixGroupIsometric F Γ) :
    MatrixGroupIsometric (actualSpherePullbackMetric F D) (actualConjugateMatrixGroup D Γ) := by
  intro U hU x y hx hy
  obtain ⟨hUO,V,hV,hrep⟩ := hU
  have hUx : OnSphere (ambientAct U x) := (actualOrthogonalMatrixDot U hUO x x).trans hx
  have hUy : Tangent (ambientAct U x) (ambientAct U y) := (actualOrthogonalMatrixDot U hUO x y).trans hy
  change actualSpherePullbackExtension F D (ambientAct U x) (ambientAct U y)=
    actualSpherePullbackExtension F D x y
  rw [actualSpherePullbackExtensionAtTangent F D _ _ hUx hUy,
    actualSpherePullbackExtensionAtTangent F D _ _ hx hy]
  unfold pullbackNorm
  rw [hrep x hx,actualConjugateMatrixTangentDerivative D U V hUO hrep x y hx hy]
  exact hIso V hV _ _ (D.intoSphere x hx) (actualSphereDiffeomorphismDerivativeTangent D x y hx hy)

theorem actualConjugateMatrixGroupCW (F : SphereMetric (Fin (n+1)))
    (D : SphereDiffeomorphism (Fin (n+1))) (Γ : Set (CWMatrix n))
    (hCW : ∀ U∈Γ,MatrixCW F U) :
    ∀ U∈actualConjugateMatrixGroup D Γ,MatrixCW (actualSpherePullbackMetric F D) U := by
  intro U hU
  obtain ⟨hUO,V,hV,hrep⟩ := hU
  obtain ⟨d,hd⟩ := hCW V hV
  refine ⟨d,?_⟩
  intro x hx
  have hUx : OnSphere (ambientAct U x) := (actualOrthogonalMatrixDot U hUO x x).trans hx
  have h := actualMetricBetweenForwardDistance _ _ D (actualPullbackMetricIsometry F D)
    x (ambientAct U x) hx hUx
  rw [hrep x hx,hd _ (D.intoSphere x hx)] at h
  exact h.symm

theorem actualConjugateMatrixEveryOriginal
    (F : SphereMetric (Fin (n+1))) (D : SphereDiffeomorphism (Fin (n+1)))
    (Γ : Set (CWMatrix n)) (hΓ : MatrixSubgroup Γ) (hIso : MatrixGroupIsometric F Γ)
    (hn : 1<n) (A : CWMatrix n) (b : ℝ) (hA : Skew A) (hb : ConstantLength A b)
    (hb0 : 0≤b) (hb1 : b<1) (hNav : NavigationSupport (pullbackNorm F D) A)
    (V : CWMatrix n) (hV : V∈Γ) :
    ∃ U∈actualConjugateMatrixGroup D Γ,∀ x,OnSphere x→
      D.f (ambientAct U x)=ambientAct V (D.f x) := by
  let G := actualSpherePullbackMetric F D
  have hGnav : NavigationSupport G.F A := by
    intro x p hx hp
    rw [actualSpherePullbackMetricSupport F D x p hx,hNav x p hx hp]
  let I := actualSphereDiffeomorphismInverse D
  let E := actualMatrixSphereDiffeomorphism V (hΓ.2.1 V hV)
  let H := actualSphereDiffeomorphismComp I (actualSphereDiffeomorphismComp E D)
  have hD := actualPullbackMetricIsometry F D
  have hI := actualMetricBetweenInverse G F D hD
  have hE := actualMatrixSphereDiffeomorphismIsometry F V (hΓ.2.1 V hV) (hIso V hV)
  have hH := actualMetricBetweenComp G F G (actualSphereDiffeomorphismComp E D) I
    (actualMetricBetweenComp G F F D E hD hE) hI
  obtain ⟨U,hUO,hUA,hrep⟩ := (actualNavigationFullIsometryCentralizer n hn G A b hA hb hb0 hb1 hGnav H).1 hH
  have he (x : Vec (Fin (n+1))) (hx : OnSphere x) :
      D.f (ambientAct U x)=ambientAct V (D.f x) := by
    rw [←hrep x hx]
    change D.f (D.inv (ambientAct V (D.f x)))=ambientAct V (D.f x)
    exact D.rightInverse _ ((actualOrthogonalMatrixDot V (hΓ.2.1 V hV) _ _).trans (D.intoSphere x hx))
  exact ⟨U,⟨hUO,V,hV,he⟩,he⟩

theorem actualDiffeomorphicCWCentralizerIff
    (F : SphereMetric (Fin (n+1))) (D : SphereDiffeomorphism (Fin (n+1)))
    (Γ : Set (CWMatrix n)) (hΓ : MatrixSubgroup Γ) (hIso : MatrixGroupIsometric F Γ)
    (hn : 1<n) (A : CWMatrix n) (b : ℝ) (hA : Skew A) (hb : ConstantLength A b)
    (hb0 : 0≤b) (hb1 : b<1) (hNav : NavigationSupport (pullbackNorm F D) A) :
    (∀ U∈Γ,MatrixCW F U)↔SphereDiffeomorphicCentralizerTransitive F Γ := by
  constructor
  · intro hCW x y hx hy
    let G := actualSpherePullbackMetric F D
    let Λ := actualConjugateMatrixGroup D Γ
    let I := actualSphereDiffeomorphismInverse D
    have hGnav : NavigationSupport G.F A := by
      intro z p hz hp
      rw [actualSpherePullbackMetricSupport F D z p hz,hNav z p hz hp]
    have hΛ := actualConjugateMatrixGroupSubgroup D Γ hΓ
    have hΛIso := actualConjugateMatrixGroupIsometric F D Γ hIso
    have hΛCW := actualConjugateMatrixGroupCW F D Γ hCW
    have hC := (actualNormalizedNavigationCWCentralizer n hn G A b hA hb hb0 hb1 hGnav Λ hΛ hΛIso).1 hΛCW
    obtain ⟨U,hUO,hUcomm,hUxy,hUIso⟩ := hC (D.inv x) (D.inv y)
      (D.invIntoSphere x hx) (D.invIntoSphere y hy)
    let E := actualMatrixSphereDiffeomorphism U hUO
    let H := actualSphereDiffeomorphismComp D (actualSphereDiffeomorphismComp E I)
    have hD := actualPullbackMetricIsometry F D
    have hI := actualMetricBetweenInverse G F D hD
    have hE := actualMatrixSphereDiffeomorphismIsometry G U hUO hUIso
    have hH := actualMetricBetweenComp F G F (actualSphereDiffeomorphismComp E I) D
      (actualMetricBetweenComp F G G I E hI hE) hD
    refine ⟨H,hH,?_,?_⟩
    · change D.f (ambientAct U (D.inv x))=y
      rw [hUxy,D.rightInverse y hy]
    · intro V hV z hz
      obtain ⟨W,hW,hrep⟩ := actualConjugateMatrixEveryOriginal F D Γ hΓ hIso hn
        A b hA hb hb0 hb1 hNav V hV
      have hz' : OnSphere (D.inv z) := D.invIntoSphere z hz
      have hWz : D.inv (ambientAct V z)=ambientAct W (D.inv z) := by
        have h := hrep (D.inv z) hz'
        rw [D.rightInverse z hz] at h
        rw [←h,D.leftInverse _ ((actualOrthogonalMatrixDot W hW.1 _ _).trans hz')]
      have hUz : OnSphere (ambientAct U (D.inv z)) :=
        (actualOrthogonalMatrixDot U hUO _ _).trans hz'
      change D.f (ambientAct U (D.inv (ambientAct V z)))=
        ambientAct V (D.f (ambientAct U (D.inv z)))
      rw [hWz]
      change D.f (matrixAct U (matrixAct W (D.inv z)))=
        matrixAct V (D.f (matrixAct U (D.inv z)))
      rw [←matrixActMulActual,hUcomm W hW,matrixActMulActual]
      exact hrep _ hUz
  · exact actualDiffeomorphicCentralizerCW F Γ hΓ

end
end HomogeneousRanders
