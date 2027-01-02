import HomogeneousRanders.ActualSphereActionOrbitDifferentialKernel
import HomogeneousRanders.ActualRadialExpLocalHomeomorph

/-! Actual dimension formula for a smoothly acted-on homogeneous
sphere. The horizontal derivative injects into the sphere tangent
plane by the exact stabilizer-kernel theorem. Its dimension is
at least the sphere dimension by the local Hausdorff argument.
The relative product chart adds the two genuine Lie dimensions. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {n:ℕ} [MulAction G (RoundSphereType n)]

theorem actualSphereOrbitExp_tangent (D:ActualFiniteMatrixEmbedding G)
    (x:RoundSphereType n) (hF:DifferentiableAt ℝ (actualSphereOrbitExp D x) 0)
    (v:actualMatrixGroupDirections D):
    Tangent x.val (fderiv ℝ (actualSphereOrbitExp D x) 0 v):=by
  let c:=fun t:ℝ=>actualSphereOrbitExp D x (t • v)
  let w:=fderiv ℝ (actualSphereOrbitExp D x) 0 v
  have hc:HasDerivAt c w 0:=actualSphereOrbitExp_derivativeLine D x hF v
  have hc0:c 0=x.val:=by simpa [c] using actualSphereOrbitExp_zero D x
  have hd:=dotCurveDerivativeActual c c 0 _ _ hc hc
  have hConst:(fun t=>dot (c t) (c t))=fun _=>(1:ℝ):=by
    funext t
    exact (actualMatrixGroupExp D (t • v) • x).property
  rw [hConst] at hd
  have he:=hd.unique (hasDerivAt_const (0:ℝ) (1:ℝ))
  change dot x.val w=0
  rw [hc0,dotComm w x.val] at he
  linarith

theorem actualRoundTangent_finrank (x:RoundSphereType n):
    Module.finrank ℝ (collapseTangentSubmodule x.val)=n:=by
  obtain ⟨C,q,hq,hC⟩:=actualRoundSphereAtlas n x.val x.property
  let E:=actualChartTangentEquiv C q hq x.val hC
  have h:=E.finrank_eq
  simpa [Vec,Module.finrank_fintype_fun_eq_card] using h.symm

theorem actualSphereHorizontal_dimensionUpper
    (D:ActualFiniteMatrixEmbedding G) (x:RoundSphereType n)
    [CompactSpace (MulAction.stabilizer G x)]
    (C:ActualRelativeGroupChart D (MulAction.stabilizer G x))
    (hF:DifferentiableAt ℝ (actualSphereOrbitExp D x) 0)
    (A:G→Vec (Fin (n+1))→Vec (Fin (n+1)))
    (hAct:∀ g (y:RoundSphereType n),A g y.val=(g • y).val)
    (hDiff:∀ g,DifferentiableAt ℝ (A g) x.val):
    Module.finrank ℝ C.M≤n:=by
  let L:C.M→ₗ[ℝ]collapseTangentSubmodule x.val:=
    LinearMap.codRestrict _ ((fderiv ℝ (actualSphereOrbitExp D x) 0).toLinearMap.comp C.M.subtype)
      (fun v=>actualSphereOrbitExp_tangent D x hF v.val)
  have hK:=actualSphereOrbitExp_ker D x hF A hAct hDiff
  have hI:Function.Injective L:=by
    apply LinearMap.ker_eq_bot.mp
    apply le_bot_iff.mp
    intro v hv
    change L v=0 at hv
    have he:fderiv ℝ (actualSphereOrbitExp D x) 0 v.val=0:=congrArg Subtype.val hv
    have hN:v.val∈actualMatrixRestrictedDirections D (MulAction.stabilizer G x):=by
      rw [←hK]
      exact he
    have hzero:v.val=0:=Submodule.disjoint_def.mp C.complement.disjoint _ v.property hN
    exact Subtype.ext hzero
  exact (LinearMap.finrank_le_finrank_of_injective hI).trans_eq (actualRoundTangent_finrank x)

theorem actualSphereHorizontal_dimension
    (D:ActualFiniteMatrixEmbedding G) (x:RoundSphereType n)
    [CompactSpace (MulAction.stabilizer G x)]
    (C:ActualRelativeGroupChart D (MulAction.stabilizer G x))
    (E:(G⧸MulAction.stabilizer G x)≃ₜRoundSphereType n)
    (hOrbit:∀ g:G,E (g:G⧸MulAction.stabilizer G x)=g • x)
    (hNorth:x=actualNorthSpherePole n)
    (hF:ContDiff ℝ 1 (actualSphereOrbitExp D x))
    (A:G→Vec (Fin (n+1))→Vec (Fin (n+1)))
    (hAct:∀ g (y:RoundSphereType n),A g y.val=(g • y).val)
    (hDiff:∀ g,DifferentiableAt ℝ (A g) x.val):
    Module.finrank ℝ C.M=n:=by
  have hE1:E ((1:G):G⧸MulAction.stabilizer G x)=actualNorthSpherePole n:=by
    rw [hOrbit,one_smul,hNorth]
  have htail:ContDiff ℝ 1 (stereoTail (n:=n)):=by unfold stereoTail;fun_prop
  have hSmooth:ContDiff ℝ 1 (fun m:C.M=>
      stereoTail (E (actualRelativeHorizontalQuotient D (MulAction.stabilizer G x) C m)).val):=by
    have he:(fun m:C.M=>stereoTail (E (actualRelativeHorizontalQuotient D (MulAction.stabilizer G x) C m)).val)=
        (stereoTail∘actualSphereOrbitExp D x∘C.M.subtypeL):=by
      funext m
      simp only [Function.comp_apply,actualRelativeHorizontalQuotient,hOrbit,actualSphereOrbitExp]
      rfl
    rw [he]
    exact htail.comp (hF.comp C.M.subtypeL.contDiff)
  exact le_antisymm (actualSphereHorizontal_dimensionUpper D x C
    ((hF.differentiable (by norm_num)) 0) A hAct hDiff)
    (actualSphereHorizontalQuotient_dimensionLower D _ C E hE1 hSmooth)

theorem actualSphereGroup_dimension_formula
    (D:ActualFiniteMatrixEmbedding G) (x:RoundSphereType n)
    [CompactSpace (MulAction.stabilizer G x)]
    (E:(G⧸MulAction.stabilizer G x)≃ₜRoundSphereType n)
    (hOrbit:∀ g:G,E (g:G⧸MulAction.stabilizer G x)=g • x)
    (hNorth:x=actualNorthSpherePole n)
    (hF:ContDiff ℝ 1 (actualSphereOrbitExp D x))
    (A:G→Vec (Fin (n+1))→Vec (Fin (n+1)))
    (hAct:∀ g (y:RoundSphereType n),A g y.val=(g • y).val)
    (hDiff:∀ g,DifferentiableAt ℝ (A g) x.val):
    Module.finrank ℝ (actualMatrixGroupDirections D)=
      n+Module.finrank ℝ (actualMatrixRestrictedDirections D (MulAction.stabilizer G x)):=by
  let H:=MulAction.stabilizer G x
  obtain ⟨C⟩:=actualRelativeGroupChart_exists D H
  have hC:=actualSphereHorizontal_dimension D x C E hOrbit hNorth hF A hAct hDiff
  let L:=LinearEquiv.ofBijective (actualVectorComplementAddition C.M (actualMatrixRestrictedDirections D H)).toLinearMap
    (actualVectorComplementAddition_bijective _ _ C.complement)
  have he:=L.finrank_eq
  rw [Module.finrank_prod,hC] at he
  exact he.symm

end
end HomogeneousRanders
