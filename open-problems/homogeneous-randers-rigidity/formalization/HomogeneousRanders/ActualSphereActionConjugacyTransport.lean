import HomogeneousRanders.ActualSphereActionJetFieldClosure
import HomogeneousRanders.ActualSphereActionSpin7Isotropy

/-! The metric consequence of a genuine smooth classical
equivariant sphere conjugacy. Equality only on the sphere
is sufficient: actual tangent curves transport the derivative.
The resulting pullback invariance is proved, not assumed. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Set Filter Topology

theorem actualSphereLinearConjugacyDerivative {ι:Type*} [Fintype ι]
    (D E:SphereDiffeomorphism ι) (U:Vec ι→L[ℝ]Vec ι)
    (h:∀ x,OnSphere x→D.f (U x)=E.f (D.f x))
    (x v:Vec ι) (hx:OnSphere x) (hv:Tangent x v):
    fderiv ℝ D.f (U x) (U v)=fderiv ℝ E.f (D.f x) (fderiv ℝ D.f x v):=by
  let γ:=actualNavigationTangentCurve x v
  obtain ⟨h0,hd,hγ⟩:=actualNavigationTangentCurveSpec x v hx hv
  have hU:=U.hasFDerivAt.comp_hasDerivAt 0 hd
  have hleft:=((D.smoothF.differentiable (by simp) (U (γ 0))).hasFDerivAt.comp_hasDerivAt 0 hU)
  have hD:=((D.smoothF.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hd)
  have hright:=((E.smoothF.differentiable (by simp) (D.f (γ 0))).hasFDerivAt.comp_hasDerivAt 0 hD)
  have he:(fun t=>D.f (U (γ t)))=(fun t=>E.f (D.f (γ t))):=funext fun t=>h _ (hγ t)
  change HasDerivAt (fun t=>D.f (U (γ t))) _ 0 at hleft
  rw [he,show γ 0=x from h0] at hleft
  rw [show γ 0=x from h0] at hright
  exact hleft.unique hright

theorem actualSphereLinearConjugacyPullbackInvariant {ι:Type*} [Fintype ι]
    (F:SphereMetric ι) (D E:SphereDiffeomorphism ι) (hE:MetricIsometry F E)
    (U:Vec ι→L[ℝ]Vec ι) (hU:∀ x,OnSphere x→OnSphere (U x))
    (h:∀ x,OnSphere x→D.f (U x)=E.f (D.f x))
    (x v:Vec ι) (hx:OnSphere x) (hv:Tangent x v):
    (actualSpherePullbackMetric F D).F (U x) (U v)=(actualSpherePullbackMetric F D).F x v:=by
  have hd:=actualSphereLinearConjugacyDerivative D E U h x v hx hv
  have hX:=D.intoSphere x hx
  have hV:=actualSphereDiffeomorphismDerivativeTangent D x v hx hv
  have hT : Tangent (U x) (U v) := by
    let γ := actualNavigationTangentCurve x v
    obtain ⟨h0,hvD,hγ⟩ := actualNavigationTangentCurveSpec x v hx hv
    have hU' : HasDerivAt (fun t=>U (γ t)) (U v) 0 := U.hasFDerivAt.comp_hasDerivAt 0 hvD
    have hdot := dotCurveDerivativeActual (fun t=>U (γ t)) (fun t=>U (γ t)) 0 _ _ hU' hU'
    have he : (fun t=>dot (U (γ t)) (U (γ t)))=(fun _=>(1:ℝ)) := funext (fun t=>hU _ (hγ t))
    rw [he] at hdot
    have hh := hdot.unique (hasDerivAt_const (0:ℝ) (1:ℝ))
    change dot (U x) (U v)=0
    simp [γ,h0,dotComm (U v) (U x)] at hh
    linarith
  change actualSpherePullbackExtension F D (U x) (U v)=actualSpherePullbackExtension F D x v
  rw [actualSpherePullbackExtensionAtTangent F D _ _ (hU x hx) hT,actualSpherePullbackExtensionAtTangent F D _ _ hx hv]
  change F.F (D.f (U x)) (fderiv ℝ D.f (U x) (U v))=F.F (D.f x) (fderiv ℝ D.f x v)
  rw [h x hx,hd]
  exact hE _ _ hX hV

def actualMatrixLinear {m:ℕ} (A:Matrix (Fin m) (Fin m) ℝ):Vec (Fin m)→L[ℝ]Vec (Fin m):=
  ({toFun:=A.mulVec,map_add':=fun _ _=>Matrix.mulVec_add _ _ _,map_smul':=fun _ _=>Matrix.mulVec_smul _ _ _}:
    Vec (Fin m)→ₗ[ℝ]Vec (Fin m)).toContinuousLinearMap

/-- A matrix action on the standard sphere is transported by a
genuine smooth sphere equivariance to original F isometries. -/
def ActualMatrixActionConjugacy {m:ℕ} (G:Matrix (Fin m) (Fin m) ℝ→Prop)
    (F:SphereMetric (Fin m)) (D:SphereDiffeomorphism (Fin m)):Prop:=
  ∀ A,G A→∃ E:SphereDiffeomorphism (Fin m),MetricIsometry F E ∧
    ∀ x,OnSphere x→D.f (A.mulVec x)=E.f (D.f x)

theorem actualMatrixActionConjugacy_invariant {m:ℕ}
    (G:Matrix (Fin m) (Fin m) ℝ→Prop) (F:SphereMetric (Fin m))
    (D:SphereDiffeomorphism (Fin m)) (hG:∀ A,G A→RealPairingMatrix A)
    (h:ActualMatrixActionConjugacy G F D):
    ActualRoundActionInvariant G (actualSpherePullbackMetric F D):=by
  intro A hA x v hx hv
  obtain ⟨E,hE,hDE⟩:=h A hA
  have hU:∀ x,OnSphere x→OnSphere (actualMatrixLinear A x):=by
    intro x hx
    change dot (A.mulVec x) (A.mulVec x)=1
    rwa [(hG A hA).2]
  exact actualSphereLinearConjugacyPullbackInvariant F D E hE (actualMatrixLinear A) hU hDE x v hx hv

theorem actualSOConjugacy_standardPresentation {n:ℕ} (hn:1<n)
    (F:SphereMetric (Fin (n+1))) (D:SphereDiffeomorphism (Fin (n+1)))
    (h:ActualMatrixActionConjugacy actualSOGroup F D):
    ActualStandardSpherePresentation n (actualSpherePullbackMetric F D):=
  Or.inl ⟨actualSOGroup,actualSO_round_isotropy (by omega),
    actualMatrixActionConjugacy_invariant actualSOGroup F D (fun A hA=>hA.1) h⟩

theorem actualG2Conjugacy_standardPresentation
    (F:SphereMetric (Fin (6+1))) (D:SphereDiffeomorphism (Fin (6+1)))
    (h:ActualMatrixActionConjugacy actualG2Group F D):
    ActualStandardSpherePresentation 6 (actualSpherePullbackMetric F D):=
  Or.inl ⟨actualG2Group,actualG2_round_isotropy,
    actualMatrixActionConjugacy_invariant actualG2Group F D (fun _ hA=>actualG2_pairing hA) h⟩

theorem actualSpin7Conjugacy_standardPresentation
    (F:SphereMetric (Fin (7+1))) (D:SphereDiffeomorphism (Fin (7+1)))
    (h:ActualMatrixActionConjugacy ActualSpin7Group F D):
    ActualStandardSpherePresentation 7 (actualSpherePullbackMetric F D):=
  Or.inl ⟨ActualSpin7Group,actualSpin7_round_isotropy,
    actualMatrixActionConjugacy_invariant ActualSpin7Group F D (fun _ hA=>spin7Group_pairing hA) h⟩

end
end HomogeneousRanders
