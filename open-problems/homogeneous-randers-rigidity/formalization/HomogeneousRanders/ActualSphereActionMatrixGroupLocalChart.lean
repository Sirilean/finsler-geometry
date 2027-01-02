import HomogeneousRanders.ActualSphereActionMatrixSmoothChart

/-! Pull the actual closed matrix-group exponential chart back
along the faithful compact group representation. This gives
an open partial homeomorphism on the original group itself,
with the exact first-coordinate local logarithm and the
exponential inverse on the chart. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff

variable {G:Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

def actualMatrixGroupDirections (D:ActualFiniteMatrixEmbedding G):Submodule ℝ D.A:=
  actualMatrixIdentityDirections D.φ.range (actualFiniteMatrixEmbedding_valueClosed D)

structure ActualMatrixGroupChartDatum (D:ActualFiniteMatrixEmbedding G) where
  M:Submodule ℝ D.A
  e:OpenPartialHomeomorph (actualMatrixGroupDirections D×M) D.A
  U:Set (actualMatrixGroupDirections D×M)
  h0:0∈U
  openU:IsOpen U
  sourceU:U⊆e.source
  forward:(e:actualMatrixGroupDirections D×M→D.A)=actualMatrixComplementExponential (actualMatrixGroupDirections D) M
  smoothInverse:∀ p∈U,ContDiffAt ℝ ∞ e.symm (e p)
  slice:∀ p∈U,e p∈actualMatrixSubgroupValues D.φ.range↔p.2=0

theorem actualMatrixGroupChartDatum_exists (D:ActualFiniteMatrixEmbedding G):
    Nonempty (ActualMatrixGroupChartDatum D):=by
  obtain ⟨M,hM⟩:=Submodule.exists_isCompl (actualMatrixGroupDirections D)
  obtain ⟨e,U,h0,hU,hSub,he,hInv,hSlice⟩:=
    actualMatrixSubgroup_expProductChart_regular D.φ.range (actualFiniteMatrixEmbedding_valueClosed D) M hM
  exact ⟨⟨M,e,U,h0,hU,hSub,he,hInv,hSlice⟩⟩

def actualMatrixGroupExp (D:ActualFiniteMatrixEmbedding G) (l:actualMatrixGroupDirections D):G:=
  (actualFiniteMatrixEmbedding_homeomorph D).symm
    ⟨NormedSpace.exp ℝ l.val,by simpa using l.property (1:ℝ)⟩

theorem actualMatrixGroupExp_value (D:ActualFiniteMatrixEmbedding G) (l:actualMatrixGroupDirections D):
    (D.φ (actualMatrixGroupExp D l)).val=NormedSpace.exp ℝ l.val:=by
  exact congrArg Subtype.val ((actualFiniteMatrixEmbedding_homeomorph D).apply_symm_apply _)

theorem actualMatrixGroupExp_continuous (D:ActualFiniteMatrixEmbedding G):
    Continuous (actualMatrixGroupExp D):=
  (actualFiniteMatrixEmbedding_homeomorph D).symm.continuous.comp
    ((NormedSpace.exp_continuous.comp continuous_subtype_val).subtype_mk _)

def actualMatrixGroupChart (D:ActualFiniteMatrixEmbedding G) (C:ActualMatrixGroupChartDatum D):
    OpenPartialHomeomorph G (actualMatrixGroupDirections D) where
  toPartialEquiv:=
    {toFun:=fun g=>(C.e.symm (D.φ g).val).1
     invFun:=actualMatrixGroupExp D
     source:={g|(D.φ g).val∈C.e '' C.U}
     target:={l|(l,0)∈C.U}
     map_source':=by
       intro g hg
       obtain ⟨p,hp,he⟩:=hg
       have hInv:C.e.symm (D.φ g).val=p:=by rw [←he,C.e.left_inv (C.sourceU hp)]
       have hp0:p.2=0:=(C.slice p hp).mp (by rw [he];exact ⟨⟨D.φ g,⟨g,rfl⟩⟩,rfl⟩)
       change ((C.e.symm (D.φ g).val).1,0)∈C.U
       rw [hInv,←hp0]
       exact hp
     map_target':=by
       intro l hl
       refine ⟨(l,0),hl,?_⟩
       rw [C.forward,actualMatrixGroupExp_value]
       simp [actualMatrixComplementExponential,NormedSpace.exp_zero]
     left_inv':=by
       intro g hg
       obtain ⟨p,hp,he⟩:=hg
       have hInv:C.e.symm (D.φ g).val=p:=by rw [←he,C.e.left_inv (C.sourceU hp)]
       have hp0:p.2=0:=(C.slice p hp).mp (by rw [he];exact ⟨⟨D.φ g,⟨g,rfl⟩⟩,rfl⟩)
       change actualMatrixGroupExp D (C.e.symm (D.φ g).val).1=g
       rw [hInv]
       apply D.injectiveφ
       apply Units.ext
       rw [actualMatrixGroupExp_value,←he,C.forward]
       simp [actualMatrixComplementExponential,hp0,NormedSpace.exp_zero]
     right_inv':=by
       intro l hl
       change (C.e.symm (D.φ (actualMatrixGroupExp D l)).val).1=l
       rw [actualMatrixGroupExp_value]
       have h:C.e (l,0)=NormedSpace.exp ℝ l.val:=by rw [C.forward];simp [actualMatrixComplementExponential,NormedSpace.exp_zero]
       rw [←h,C.e.left_inv (C.sourceU hl)]}
  continuousOn_toFun:=by
    apply continuous_fst.comp_continuousOn
    exact C.e.continuousOn_symm.comp (Units.continuous_val.comp D.continuousφ).continuousOn
      (fun g hg=>by obtain ⟨p,hp,he⟩:=hg;rw [←he];exact C.e.map_source (C.sourceU hp))
  continuousOn_invFun:=(actualMatrixGroupExp_continuous D).continuousOn
  open_source:=(C.e.isOpen_image_of_subset_source C.openU C.sourceU).preimage (Units.continuous_val.comp D.continuousφ)
  open_target:=C.openU.preimage (continuous_id.prodMk continuous_const)

theorem actualMatrixGroupChart_one (D:ActualFiniteMatrixEmbedding G)
    (C:ActualMatrixGroupChartDatum D):(1:G)∈(actualMatrixGroupChart D C).source:=by
  refine ⟨0,C.h0,?_⟩
  rw [C.forward,map_one]
  simp [actualMatrixComplementExponential,NormedSpace.exp_zero]

end
end HomogeneousRanders
