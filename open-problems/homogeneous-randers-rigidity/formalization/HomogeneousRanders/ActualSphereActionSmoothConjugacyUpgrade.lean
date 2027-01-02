import HomogeneousRanders.ActualSphereActionRegularSmoothInverse

/-! Upgrade the genuine topological equivariance of a compact
group action to smooth equivariance, in the exact actual
Finsler-sphere geometry needed for standard-action transport.
The classical existence of a standard linear topological action
is an input only; no Lieification or Biller theorem is claimed
here. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff

theorem actualSubgroupContinuousConjugacySmoothDiffeomorphism {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas) (hShort:ActualUniformShortNonconjugate F)
    {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    (σ:G→*ActualFinslerIsometryGroup F)
    (hσ:letI:=actualIsometryGroupTopology F;Continuous σ)
    (ρ:G→* (Vec (Fin (n+1))→L[ℝ]Vec (Fin (n+1)))) (hρ:Continuous ρ)
    (hOrth:∀ g v,dot (ρ g v) (ρ g v)=dot v v)
    (C:RoundSphereType n≃ₜRoundSphereType n)
    (hC:∀ g:G,∀ x:RoundSphereType n,(C ((σ g).val x)).val=ρ g (C x).val)
    (hTrans:∀ x y:RoundSphereType n,∃ g:G,(σ g).val x=y):
    ∃ D:SphereDiffeomorphism (Fin (n+1)),
      ∀ g:G,∀ x:RoundSphereType n,D.f ((σ g).val x).val=ρ g (D.f x.val):=by
  obtain ⟨b,hb,hS,hEq⟩:=actualSubgroupContinuousConjugacySmoothMap hn P hShort σ hσ ρ hρ hOrth C hC
  have hSurj:=actualEquivariantSphereMap_surjective σ ρ C hC hTrans b hS hEq
  have hReg:=actualEquivariantSphereMap_tangentInjective σ ρ hTrans b hb hS hEq hSurj
  exact ⟨actualRegularSphereDiffeomorphism hn b hb hS hReg hSurj,hEq⟩

end
end HomogeneousRanders
