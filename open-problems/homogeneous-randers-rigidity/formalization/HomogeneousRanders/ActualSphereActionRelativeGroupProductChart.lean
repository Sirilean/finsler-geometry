import HomogeneousRanders.ActualSphereActionRelativeProductChart

/-! Convert the relative logarithmic product chart into an
actual local homeomorphism of the original compact group.
The vertical factor is the exact closed-subgroup direction
space, not an assumed abstract submanifold. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
variable {G:Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

structure ActualRelativeGroupChart (D:ActualFiniteMatrixEmbedding G)
    (H:Subgroup G) [CompactSpace H] where
  M:Submodule ℝ (actualMatrixGroupDirections D)
  complement:IsCompl M (actualMatrixRestrictedDirections D H)
  e:OpenPartialHomeomorph (M×actualMatrixRestrictedDirections D H) G
  U:Set (M×actualMatrixRestrictedDirections D H)
  zeroMem:0∈U
  openU:IsOpen U
  sourceU:U⊆e.source
  atZero:e 0=1
  forward:∀ p∈U,e p=actualMatrixGroupExp D p.1.val*actualMatrixGroupExp D p.2.val

theorem actualRelativeGroupChart_exists (D:ActualFiniteMatrixEmbedding G)
    (H:Subgroup G) [CompactSpace H]:
    Nonempty (ActualRelativeGroupChart D H):=by
  let N:=actualMatrixRestrictedDirections D H
  obtain ⟨M,hM⟩:=Submodule.exists_isCompl N
  obtain ⟨e,U,h0,hU,hSub,hE0,hForward⟩:=actualRelativeExpProduct_localChart D M N hM.symm
  obtain ⟨C⟩:=actualMatrixGroupChartDatum_exists D
  let c:=actualMatrixGroupChart.{_,_,0} D C
  have c0:(0:actualMatrixGroupDirections D)∈c.target:=C.h0
  let E:=e.trans c.symm
  let V:=U∩e ⁻¹' c.target
  have hV0:(0:M×N)∈V:=⟨h0,by change e 0∈c.target;rw [hE0];exact c0⟩
  have hV:IsOpen V:=by
    have hE:ContinuousOn e U:=e.continuousOn.mono hSub
    exact hE.isOpen_inter_preimage hU c.open_target
  have hSrc:V⊆E.source:=fun p hp=>⟨hSub hp.1,hp.2⟩
  have h0E:E 0=1:=by
    change actualMatrixGroupExp D (e 0)=1
    rw [hE0]
    apply D.injectiveφ
    apply Units.ext
    rw [actualMatrixGroupExp_value,map_one]
    change NormedSpace.exp ℝ (0:D.A)=1
    exact NormedSpace.exp_zero
  exact ⟨{
    M:=M,complement:=hM.symm,e:=E,U:=V,zeroMem:=hV0,openU:=hV,
    sourceU:=hSrc,atZero:=h0E,forward:=fun p hp=>hForward p hp.1}⟩

theorem actualRelativeGroupChart_image_open (D:ActualFiniteMatrixEmbedding G)
    (H:Subgroup G) [CompactSpace H] (C:ActualRelativeGroupChart D H):
    IsOpen (C.e '' C.U)∧(1:G)∈C.e '' C.U:=
  ⟨C.e.isOpen_image_of_subset_source C.openU C.sourceU,⟨0,C.zeroMem,C.atZero⟩⟩

theorem actualRelativeGroupChart_local_decomposition (D:ActualFiniteMatrixEmbedding G)
    (H:Subgroup G) [CompactSpace H] (C:ActualRelativeGroupChart D H):
    ∀ᶠ g in 𝓝 (1:G),∃ m:C.M,∃ h:H,
      g=actualMatrixGroupExp D m.val*h.val:=by
  have h:=actualRelativeGroupChart_image_open D H C
  filter_upwards [h.1.mem_nhds h.2] with g hg
  obtain ⟨p,hp,rfl⟩:=hg
  let h:H:=⟨actualMatrixGroupExp D p.2.val,actualMatrixRestrictedDirections_exp_mem D H p.2.property⟩
  exact ⟨p.1,h,C.forward p hp⟩

end
end HomogeneousRanders
