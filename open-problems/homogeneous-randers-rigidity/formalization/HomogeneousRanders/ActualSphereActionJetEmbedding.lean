import HomogeneousRanders.ActualSphereActionJetUniqueness

/-! Genuine finite-dimensional one-jet injection for the
actual isometry group, independent of ambient extensions.
This is an algebraic/analytic injection, not yet a claim
that its image is a closed Lie subgroup. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Set Filter Topology

theorem actualSphereRestrictionDerivativeEqual {ι:Type*} [Fintype ι]
    (D E:SphereDiffeomorphism ι)
    (h:∀ x,OnSphere x→D.f x=E.f x)
    (x v:Vec ι) (hx:OnSphere x) (hv:Tangent x v):
    fderiv ℝ D.f x v=fderiv ℝ E.f x v:=by
  let γ:=actualNavigationTangentCurve x v
  obtain ⟨h0,hd,hγ⟩:=actualNavigationTangentCurveSpec x v hx hv
  have hD:HasDerivAt (fun t=>D.f (γ t)) (fderiv ℝ D.f x v) 0:=by
    have H:=((D.smoothF.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hd)
    rw [show γ 0=x from h0] at H;exact H
  have hE:HasDerivAt (fun t=>E.f (γ t)) (fderiv ℝ E.f x v) 0:=by
    have H:=((E.smoothF.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hd)
    rw [show γ 0=x from h0] at H;exact H
  have he:(fun t=>D.f (γ t))=(fun t=>E.f (γ t)):=funext fun t=>h _ (hγ t)
  rw [he] at hD
  exact hD.unique hE

theorem actualSphereIsometryEqualFromJet {n:ℕ} (hn:1<n)
    (F:SphereMetric (Fin (n+1))) (hAtlas:HasAtlas (ι:=Fin (n+1)) n)
    (D E:SphereDiffeomorphism (Fin (n+1))) (hD:MetricIsometry F D) (hE:MetricIsometry F E)
    (x:RoundSphereType n) (hDx:D.f x.val=E.f x.val)
    (hjet:∀ v,Tangent x.val v→fderiv ℝ D.f x.val v=fderiv ℝ E.f x.val v):
    ∀ y:RoundSphereType n,D.f y.val=E.f y.val:=by
  let A:=actualSphereDiffeomorphismComp (actualSphereDiffeomorphismInverse E) D
  have hA:MetricIsometry F A:=actualMetricBetweenComp F F F D (actualSphereDiffeomorphismInverse E) hD
    (actualArbitraryMetricIsometryInverse F E hE)
  have hAx:A.f x.val=x.val:=by
    change E.inv (D.f x.val)=x.val
    rw [hDx,E.leftInverse x.val x.property]
  have hAd:∀ v,Tangent x.val v→fderiv ℝ A.f x.val v=v:=by
    intro v hv
    change fderiv ℝ (actualSphereDiffeomorphismComp (actualSphereDiffeomorphismInverse E) D).f x.val v=_
    rw [actualSphereDiffeomorphismCompDerivative,hDx,hjet v hv]
    exact actualSphereDiffeomorphismDerivativeLeftInverse E x.val v x.property hv
  have he:=actualSphereIsometryIdentityFromJet hn F hAtlas A hA x hAx hAd
  intro y
  have hy:=he y
  change E.inv (D.f y.val)=y.val at hy
  have H:=congrArg E.f hy
  rwa [E.rightInverse _ (D.intoSphere _ y.property)] at H

def actualIsometryRepresentative {ι:Type*} [Fintype ι] {F:SphereMetric ι}
    (A:ActualFinslerIsometryGroup F):SphereDiffeomorphism ι:=
  Classical.choose A.property

theorem actualIsometryRepresentative_spec {ι:Type*} [Fintype ι] {F:SphereMetric ι}
    (A:ActualFinslerIsometryGroup F):
    MetricIsometry F (actualIsometryRepresentative A) ∧ actualSpherePermutation (actualIsometryRepresentative A)=A.val:=
  Classical.choose_spec A.property

def actualIsometryGlobalJet {n:ℕ} {F:SphereMetric (Fin (n+1))}
    (x:RoundSphereType n) (A:ActualFinslerIsometryGroup F):
    Vec (Fin (n+1))×(Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1))):=
  (A.val x |>.val,(fderiv ℝ (actualIsometryRepresentative A).f x.val).comp
    ((tangentInclusionCLM x.val).comp (tangentProjectionLinear x.val x.property).toContinuousLinearMap))

theorem actualIsometryGlobalJet_independent {n:ℕ} {F:SphereMetric (Fin (n+1))}
    (x:RoundSphereType n) (A:ActualFinslerIsometryGroup F)
    (D:SphereDiffeomorphism (Fin (n+1))) (hD:actualSpherePermutation D=A.val):
    (actualIsometryGlobalJet x A).2=(fderiv ℝ D.f x.val).comp ((tangentInclusionCLM x.val).comp (tangentProjectionLinear x.val x.property).toContinuousLinearMap):=by
  have he:∀ y,OnSphere y→(actualIsometryRepresentative A).f y=D.f y:=by
    intro y hy
    have h:actualSpherePermutation (actualIsometryRepresentative A)=actualSpherePermutation D:=
      (actualIsometryRepresentative_spec A).2.trans hD.symm
    exact congrArg Subtype.val (congrFun (congrArg Equiv.toFun h) ⟨y,hy⟩)
  apply ContinuousLinearMap.ext;intro v
  change fderiv ℝ (actualIsometryRepresentative A).f x.val (tangentProjection x.val v)=
    fderiv ℝ D.f x.val (tangentProjection x.val v)
  exact actualSphereRestrictionDerivativeEqual _ _ he x.val _ x.property (normalProjectionNormal _ _ x.property)

theorem actualIsometryGlobalJet_injective {n:ℕ} (hn:1<n) (F:SphereMetric (Fin (n+1)))
    (hAtlas:HasAtlas (ι:=Fin (n+1)) n) (x:RoundSphereType n):
    Function.Injective (actualIsometryGlobalJet (F:=F) x):=by
  intro A B hAB
  let D:=actualIsometryRepresentative A
  let E:=actualIsometryRepresentative B
  obtain ⟨hD,hDA⟩:=actualIsometryRepresentative_spec A
  obtain ⟨hE,hEB⟩:=actualIsometryRepresentative_spec B
  have hDx:D.f x.val=E.f x.val:=by
    have h:=congrArg Prod.fst hAB
    change (A.val x).val=(B.val x).val at h
    rw [←hDA,←hEB] at h
    exact h
  have hjet:∀ v,Tangent x.val v→fderiv ℝ D.f x.val v=fderiv ℝ E.f x.val v:=by
    intro v hv
    have h:=congrArg (fun p=>p.2 v) hAB
    change fderiv ℝ D.f x.val (tangentProjection x.val v)=fderiv ℝ E.f x.val (tangentProjection x.val v) at h
    rwa [normalProjectionFormula _ _ x.property,show dot x.val v=0 from hv,zero_smul,sub_zero] at h
  have h:=actualSphereIsometryEqualFromJet hn F hAtlas D E hD hE x hDx hjet
  apply Subtype.ext
  rw [←hDA,←hEB]
  apply Equiv.ext;intro y
  exact Subtype.ext (h y)

end
end HomogeneousRanders
