import HomogeneousRanders.ActualSphereActionJetSmoothMap

/-! The limit field is an actual local homeomorphism: its
invertible tangent map preserves the F-radius exactly and
intertwines the two actual radial exponential neighborhoods.
Compactness and simple connectivity of the sphere give a
global bijection. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff

theorem sphereJetTangentMap_injective {n:ℕ} {F:SphereMetric (Fin (n+1))}
    (J:SphereJetField n) (hJ:J∈actualIsometryJetClosure F) (x:RoundSphereType n):
    Function.Injective (sphereJetTangentMap J hJ x):=by
  intro u v h
  by_contra hne
  have h0:(sphereJetTangentMap J hJ x (u-v)).val≠0:=
    sphereJetTangentMap_nonzero J hJ x (u-v) (fun H=>hne (sub_eq_zero.mp (Subtype.ext H)))
  rw [map_sub,h,sub_self] at h0
  exact h0 rfl

def sphereJetTangentEquiv {n:ℕ} {F:SphereMetric (Fin (n+1))}
    (hAtlas:HasAtlas (ι:=Fin (n+1)) n)
    (J:SphereJetField n) (hJ:J∈actualIsometryJetClosure F) (x:RoundSphereType n):
    collapseTangentSubmodule x.val≃L[ℝ]collapseTangentSubmodule (sphereJetPoint J hJ x).val:=
  (LinearEquiv.ofBijective (sphereJetTangentMap J hJ x).toLinearMap
    ⟨sphereJetTangentMap_injective J hJ x,
      actualTangentInjectiveSurjective hAtlas _ _ x.property (sphereJetPoint J hJ x).property _
        (sphereJetTangentMap_injective J hJ x)⟩).toContinuousLinearEquiv

theorem sphereJetTangentEquiv_gauge {n:ℕ} {F:SphereMetric (Fin (n+1))}
    (hAtlas:HasAtlas (ι:=Fin (n+1)) n)
    (J:SphereJetField n) (hJ:J∈actualIsometryJetClosure F) (x:RoundSphereType n)
    (v:collapseTangentSubmodule x.val):
    F.F (sphereJetPoint J hJ x).val (sphereJetTangentEquiv hAtlas J hJ x v).val=F.F x.val v.val:=
  (actualIsometryJetClosure_preservesGauge J hJ x v.val v.property).2

def sphereJetRadiusHomeomorph {n:ℕ} {F:SphereMetric (Fin (n+1))}
    (hAtlas:HasAtlas (ι:=Fin (n+1)) n)
    (J:SphereJetField n) (hJ:J∈actualIsometryJetClosure F) (x:RoundSphereType n) (ε:ℝ):
    {v:collapseTangentSubmodule x.val | F.F x.val v.val<ε}≃ₜ
    {v:collapseTangentSubmodule (sphereJetPoint J hJ x).val | F.F (sphereJetPoint J hJ x).val v.val<ε}:=by
  let B:=sphereJetTangentEquiv hAtlas J hJ x
  have hB:=sphereJetTangentEquiv_gauge hAtlas J hJ x
  refine {toFun:=fun v=>⟨B v.val,(hB v.val).trans_lt v.property⟩
          invFun:=fun w=>⟨B.symm w.val,?_⟩
          left_inv:=fun v=>Subtype.ext (B.symm_apply_apply v.val)
          right_inv:=fun w=>Subtype.ext (B.apply_symm_apply w.val)
          continuous_toFun:=by exact continuous_iff_continuousAt.mpr fun v=>tendsto_subtype_rng.mpr (B.continuous.comp continuous_subtype_val).continuousAt
          continuous_invFun:=by exact continuous_iff_continuousAt.mpr fun v=>tendsto_subtype_rng.mpr (B.symm.continuous.comp continuous_subtype_val).continuousAt}
  have H:=hB (B.symm w.val)
  rw [B.apply_symm_apply] at H
  exact H.symm.trans_lt w.property

theorem sphereJetPoint_localHomeomorph {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas)
    (J:SphereJetField n) (hJ:J∈actualIsometryJetClosure F):
    IsLocalHomeomorph (sphereJetPoint J hJ):=by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  let y:=sphereJetPoint J hJ x
  obtain ⟨εx,hεx,hEx⟩:=actualBoundaryZeroExponentialOpen hn F hAtlas x.val x.property 1 (by norm_num)
    P.A P.smoothA P.compactA P.registerA P.flow P.initial P.solution P.unitInvariant
  obtain ⟨εy,hεy,hEy⟩:=actualBoundaryZeroExponentialOpen hn F hAtlas y.val y.property 1 (by norm_num)
    P.A P.smoothA P.compactA P.registerA P.flow P.initial P.solution P.unitInvariant
  let ε:=min εx εy
  have hε:0<ε:=lt_min hεx hεy
  let Ux:Set (collapseTangentSubmodule x.val):={v|F.F x.val v.val<ε}
  let Uy:Set (collapseTangentSubmodule y.val):={v|F.F y.val v.val<ε}
  have hUx:IsOpen Ux:=isOpen_lt (actualBoundaryTangentNormContinuous (by omega) F hAtlas x.val x.property) continuous_const
  have hUy:IsOpen Uy:=isOpen_lt (actualBoundaryTangentNormContinuous (by omega) F hAtlas y.val y.property) continuous_const
  have hsubx:Ux⊆{v|F.F x.val v.val<εx}:=fun v h=>lt_of_lt_of_le (show F.F x.val v.val<ε from h) (min_le_left εx εy)
  have hsuby:Uy⊆{v|F.F y.val v.val<εy}:=fun v h=>lt_of_lt_of_le (show F.F y.val v.val<ε from h) (min_le_right εx εy)
  let Ex:=Ux.restrict (actualRadialExp P x.val x.property)
  let Ey:=Uy.restrict (actualRadialExp P y.val y.property)
  have hEx':IsOpenEmbedding Ex:=hEx.comp ⟨IsEmbedding.inclusion hsubx,by rw [Set.range_inclusion];exact isOpen_induced hUx⟩
  have hEy':IsOpenEmbedding Ey:=hEy.comp ⟨IsEmbedding.inclusion hsuby,by rw [Set.range_inclusion];exact isOpen_induced hUy⟩
  let L:=sphereJetRadiusHomeomorph hAtlas J hJ x ε
  have hCon:(sphereJetPoint J hJ) ∘ Ex=Ey ∘ L:=by
    funext v
    exact sphereJetRadialEquivariance P J hJ x v.val
  let W:=Set.range Ex
  have hW:IsOpen W:=hEx'.isOpen_range
  have hxW:x∈W:=by
    have h0:0∈Ux:=by change F.F x.val 0<ε;rwa [F.zero x.val x.property]
    refine ⟨⟨0,h0⟩,?_⟩
    exact actualBoundaryRadialFlowEndpointZero F x.val x.property 1 P.flow P.unitInvariant 0 rfl
  let e:Ux≃W:=Equiv.ofBijective (fun v=>⟨Ex v,⟨v,rfl⟩⟩)
    ⟨fun u v h=>hEx'.injective (congrArg Subtype.val h),fun y=>by obtain ⟨v,hv⟩:=y.property;exact ⟨v,Subtype.ext hv⟩⟩
  have hec:Continuous e:=hEx'.continuous.subtype_mk _
  have heo:IsOpenMap e:=((hEx'.isEmbedding).codRestrict W (fun v=>⟨v,rfl⟩)).isOpenEmbedding_of_surjective e.surjective |>.isOpenMap
  let H:=e.toHomeomorphOfContinuousOpen hec heo
  refine ⟨W,hW.mem_nhds hxW,?_⟩
  have hR:W.restrict (sphereJetPoint J hJ)=((sphereJetPoint J hJ) ∘ Ex) ∘ H.symm:=by
    funext z
    change sphereJetPoint J hJ z.val=sphereJetPoint J hJ (Ex (H.symm z))
    exact congrArg (sphereJetPoint J hJ) (congrArg Subtype.val (H.apply_symm_apply z)).symm
  rw [hR,hCon]
  exact (hEy'.comp L.isOpenEmbedding).comp H.symm.isOpenEmbedding

theorem sphereJetPoint_bijective {n:ℕ} (hn:1<n)
    {F:SphereMetric (Fin (n+1))} {hAtlas:HasAtlas (ι:=Fin (n+1)) n}
    (P:ActualUnitFlowFamily F hAtlas)
    (J:SphereJetField n) (hJ:J∈actualIsometryJetClosure F):
    Function.Bijective (sphereJetPoint J hJ):=by
  letI:=actualCoordinateSphereCompactSpace n
  letI:=sphereCoordinatePathConnected n (by omega)
  have hL:=sphereJetPoint_localHomeomorph hn P J hJ
  have hi:=sphereCompactLocalHomeomorphNoReturn (by omega:2≤n) (sphereJetPoint J hJ) hL
  have hc:IsClosed (Set.range (sphereJetPoint J hJ)):=(isCompact_range hL.continuous).isClosed
  have ho:IsOpen (Set.range (sphereJetPoint J hJ)):=by rw [←Set.image_univ];exact hL.isOpenMap _ isOpen_univ
  have hN:(Set.range (sphereJetPoint J hJ)).Nonempty:=Set.range_nonempty _
  have hu:=IsClopen.eq_univ ⟨hc,ho⟩ hN
  refine ⟨hi,?_⟩
  intro y
  show y∈Set.range (sphereJetPoint J hJ)
  rw [hu];exact mem_univ _

end
end HomogeneousRanders
