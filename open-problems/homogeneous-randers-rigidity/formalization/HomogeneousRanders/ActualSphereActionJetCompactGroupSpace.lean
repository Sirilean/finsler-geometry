import HomogeneousRanders.ActualSphereActionJetSmoothInverse

/-! The genuine pointwise jet range is closed, hence compact.
The projection onto the tangent space is included in every
coordinate jet; it therefore remains in every limit. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped BigOperators ContDiff

theorem sphereJetLinear_projection {n:ℕ} {F:SphereMetric (Fin (n+1))}
    (J:SphereJetField n) (hJ:J∈actualIsometryJetClosure F)
    (x:RoundSphereType n) (u:Vec (Fin (n+1))):
    sphereJetLinear J x u=sphereJetLinear J x (tangentProjection x.val u):=by
  let C:Set (SphereJetField n):={K|sphereJetLinear K x u=sphereJetLinear K x (tangentProjection x.val u)}
  have hc:IsClosed C:=isClosed_eq (sphereJetLinear_eval_continuous x u) (sphereJetLinear_eval_continuous x _)
  have hsub:Set.range (actualIsometryJetField (F:=F))⊆C:=by
    rintro K ⟨A,rfl⟩
    change sphereJetLinear (actualIsometryJetField A) x u=
      sphereJetLinear (actualIsometryJetField A) x (tangentProjection x.val u)
    rw [actualIsometryJetField_linear,actualIsometryJetField_linear]
    change fderiv ℝ (actualIsometryRepresentative A).f x.val (tangentProjection x.val u)=
      fderiv ℝ (actualIsometryRepresentative A).f x.val (tangentProjection x.val (tangentProjection x.val u))
    have ht:=normalProjectionNormal x.val u x.property
    have hp:tangentProjection x.val (tangentProjection x.val u)=tangentProjection x.val u:=by
      funext i
      unfold tangentProjection at ⊢
      have H:dot x.val (tangentProjection x.val u)=0:=ht
      unfold tangentProjection at H
      rw [H,zero_div,zero_mul,sub_zero]
    rw [hp]
  exact closure_minimal hsub hc hJ

theorem sphereJetLinear_column {n:ℕ} (J:SphereJetField n) (x:RoundSphereType n)
    (i:Fin (n+1)):sphereJetLinear J x (localBasis i)=(J x).2 i:=by
  rw [sphereJetLinear_apply]
  simp [localBasis]

theorem actualIsometryJetClosure_realizes {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F)
    (J:SphereJetField n) (hJ:J∈actualIsometryJetClosure F):
    J∈Set.range (actualIsometryJetField (F:=F)):=by
  let D:=sphereJetDiffeomorphism hn P hShort J hJ
  let A:ActualFinslerIsometryGroup F:=
    ⟨actualSpherePermutation D,D,sphereJetDiffeomorphism_isometry hn P hShort J hJ,rfl⟩
  refine ⟨A,?_⟩
  funext x
  apply Prod.ext
  · exact sphereJetAmbientMap_onSphere J hJ x
  · funext i
    change (actualIsometryGlobalJet x A).2 (localBasis i)=(J x).2 i
    rw [actualIsometryGlobalJet_independent x A D rfl]
    change fderiv ℝ (sphereJetAmbientMap J hJ) x.val (tangentProjection x.val (localBasis i))=(J x).2 i
    rw [sphereJetAmbientMap_derivative hn P hShort J hJ x _ (normalProjectionNormal _ _ x.property),
      ←sphereJetLinear_projection J hJ x (localBasis i),sphereJetLinear_column]

theorem actualIsometryJetRange_closed {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F):
    IsClosed (Set.range (actualIsometryJetField (F:=F))):=by
  rw [←closure_eq_iff_isClosed]
  exact Set.Subset.antisymm (fun J hJ=>actualIsometryJetClosure_realizes hn P hShort J hJ) subset_closure

theorem actualIsometryJetRange_compact {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F):
    IsCompact (Set.range (actualIsometryJetField (F:=F))):=by
  have h:=actualIsometryJetRange_closed hn P hShort
  rw [←h.closure_eq]
  exact actualIsometryJetClosureCompact hn F

end
end HomogeneousRanders
