import HomogeneousRanders.ActualSphereActionConnectedReduction
import HomogeneousRanders.ActualRadialExpLocalHomeomorph

/-! The actual unit geodesic ODE, including the converse
registration of every genuine UnitGeodesic, makes each smooth
Finsler isometry determined locally by the value and tangent
derivative at one point. This is a genuine finite-jet step toward
the isometry-group theorem; global Lie structure is separate. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set

theorem actualSphereGeodesicStateODE {ι:Type*} [Fintype ι] {n:ℕ}
    {F:SphereMetric ι} {hAtlas:HasAtlas (ι:=ι) n}
    (P:ActualUnitFlowFamily F hAtlas) (γ:ℝ→Vec ι) (hγ:UnitGeodesic n F γ)
    (t:ℝ):
    HasDerivAt (fun r=>(γ r,deriv γ r)) (P.A (γ t,deriv γ t)) t:=by
  have h:=actualGeodesicPhaseDerivative F hAtlas γ hγ t
  rw [P.registerA (hγ.2.1 t)] at h
  exact h

theorem actualSphereGeodesicFlowUnique {ι:Type*} [Fintype ι] {n:ℕ}
    {F:SphereMetric ι} {hAtlas:HasAtlas (ι:=ι) n}
    (P:ActualUnitFlowFamily F hAtlas) (γ:ℝ→Vec ι) (hγ:UnitGeodesic n F γ):
    ∀ t,(γ t,deriv γ t)=P.flow (γ 0,deriv γ 0) t:=by
  intro t
  exact (actualGeodesicIdentifiedWithUnitFlow F hAtlas P γ hγ t).symm

theorem actualSphereIsometryUnitFlow {ι:Type*} [Fintype ι] {n:ℕ}
    {F:SphereMetric ι} {hAtlas:HasAtlas (ι:=ι) n}
    (P:ActualUnitFlowFamily F hAtlas) (D:SphereDiffeomorphism ι) (hD:MetricIsometry F D)
    (x y:Vec ι) (hx:OnSphere x) (hy:Tangent x y) (hu:F.F x y=1):
    ∀ t,D.f (P.flow (x,y) t).1=(P.flow (D.f x,fderiv ℝ D.f x y) t).1:=by
  let γ:=fun t=>(P.flow (x,y) t).1
  let δ:=fun t=>D.f (γ t)
  have hγ:=P.geodesic (x,y) ⟨hx,hy,hu⟩
  have hδ:=actualArbitraryIsometryUnitGeodesic F D hD γ hγ.1
  have hγ0:γ 0=x:=congrArg Prod.fst (P.initial (x,y))
  have hγd:deriv γ 0=y:=(hγ.2 0).trans (congrArg Prod.snd (P.initial (x,y)))
  have hδ0:δ 0=D.f x:=by unfold δ;rw [hγ0]
  have hδd:deriv δ 0=fderiv ℝ D.f x y:=by
    have H:=((D.smoothF.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0
      (hγ.1.1.differentiable (by simp) 0).hasDerivAt).deriv
    rw [hγ0,hγd] at H
    exact H
  intro t
  have h:=actualSphereGeodesicFlowUnique P δ hδ t
  rw [hδ0,hδd] at h
  exact congrArg Prod.fst h

theorem actualSphereIsometryRadialExp {n:ℕ}
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (D:SphereDiffeomorphism (Fin (n+1))) (hD:MetricIsometry F D)
    (x:Vec (Fin (n+1))) (hx:OnSphere x) (v:collapseTangentSubmodule x):
    D.f (actualRadialExp P x hx v).val=
      (actualRadialExp P (D.f x) (D.intoSphere x hx)
        ⟨fderiv ℝ D.f x v.val,actualSphereDiffeomorphismDerivativeTangent D x v.val hx v.property⟩).val:=by
  by_cases hv:v.val=0
  · unfold actualRadialExp
    rw [actualBoundaryRadialFlowEndpointZero F x hx 1 P.flow P.unitInvariant v hv,
      actualBoundaryRadialFlowEndpointZero F (D.f x) (D.intoSphere x hx) 1 P.flow P.unitInvariant _ (by simp [hv])]
  · have hDn:fderiv ℝ D.f x v.val≠0:=by
      intro h
      have H:=actualSphereDiffeomorphismDerivativeLeftInverse D x v.val hx v.property
      rw [h,map_zero] at H
      exact hv H.symm
    have hr:F.F x v.val>0:=F.positive x v.val hx v.property hv
    have hFD:=hD x v.val hx v.property
    let r:=F.F x v.val
    let y:=r⁻¹ • v.val
    have hy:Tangent x y:=tangentScaled x v.val _ v.property
    have hu:F.F x y=1:=by unfold y;rw [F.posHomogeneous x v.val _ hx v.property (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']
    unfold actualRadialExp
    rw [actualBoundaryRadialFlowEndpointPositive F x hx 1 P.flow P.unitInvariant v hr,one_mul,
      actualBoundaryRadialFlowEndpointPositive F (D.f x) (D.intoSphere x hx) 1 P.flow P.unitInvariant _ (F.positive _ _ (D.intoSphere x hx) (actualSphereDiffeomorphismDerivativeTangent D x v.val hx v.property) hDn),one_mul]
    change D.f (P.flow (x,y) r).1=(P.flow (D.f x,(F.F (D.f x) (fderiv ℝ D.f x v.val))⁻¹ • fderiv ℝ D.f x v.val) (F.F (D.f x) (fderiv ℝ D.f x v.val))).1
    rw [hFD,←map_smul]
    exact actualSphereIsometryUnitFlow P D hD x y hx hy hu r

end
end HomogeneousRanders
