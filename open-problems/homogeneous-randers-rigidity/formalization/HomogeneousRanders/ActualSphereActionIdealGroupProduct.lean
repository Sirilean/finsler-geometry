import HomogeneousRanders.ActualSphereActionIdealNormalGroups

/-! The actual closed connected normal subgroups associated
to an orthogonal Lie ideal split generate the whole connected
group. A common element of the two commuting factors is
central. This establishes a group-level product, but does not
assert finite intersections for arbitrary ideal closures. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure

section
variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]

end

theorem actualMatrixIdealExpGroup_mono {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G)
    {I J:Submodule ℝ (actualMatrixGroupDirections D)} (h:I≤J):
    actualMatrixIdealExpGroup D I≤actualMatrixIdealExpGroup D J:=
  Subgroup.closure_mono (Set.image_mono h)

theorem actualMatrixIdealExpGroup_sup_commuting {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (D:ActualFiniteMatrixEmbedding G)
    {I J:Submodule ℝ (actualMatrixGroupDirections D)}
    (h:∀ x∈I,∀ y∈J,actualMatrixGroupBracket D x y=0):
    actualMatrixIdealExpGroup D (I⊔J)=
      actualMatrixIdealExpGroup D I⊔actualMatrixIdealExpGroup D J:=by
  apply le_antisymm ?_ (sup_le (actualMatrixIdealExpGroup_mono D le_sup_left)
    (actualMatrixIdealExpGroup_mono D le_sup_right))
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨u,hu,v,hv,rfl⟩:=Submodule.mem_sup.mp hx
  rw [actualMatrixGroupExp_add_commute D u v (actualMatrixBracket_zero_commute D (h u hu v hv))]
  exact (actualMatrixIdealExpGroup D I⊔actualMatrixIdealExpGroup D J).mul_mem
    ((le_sup_left : actualMatrixIdealExpGroup D I ≤ actualMatrixIdealExpGroup D I ⊔ actualMatrixIdealExpGroup D J) (actualMatrixIdealExpGroup_generator D hu))
    ((le_sup_right : actualMatrixIdealExpGroup D J ≤ actualMatrixIdealExpGroup D I ⊔ actualMatrixIdealExpGroup D J) (actualMatrixIdealExpGroup_generator D hv))

theorem actualMatrixIdealExpGroup_top {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [ConnectedSpace G] (D:ActualFiniteMatrixEmbedding G):
    actualMatrixIdealExpGroup D ⊤=⊤:=by
  unfold actualMatrixIdealExpGroup
  change Subgroup.closure (actualMatrixGroupExp D '' Set.univ) = ⊤
  rw [Set.image_univ,actualMatrixGroupExp_generate D]

theorem actualMatrixIdealClosedGroup_split_generates {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [ConnectedSpace G]
    (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) [IsProbabilityMeasure μ] [IsOpenPosMeasure μ] [IsMulLeftInvariant μ]
    {I:Submodule ℝ (actualMatrixGroupDirections D)} (hI:ActualMatrixLieIdeal D I):
    let J:=LinearMap.BilinForm.orthogonal (actualMatrixGroupAveragedBilinear D μ) I
    actualMatrixIdealClosedGroup D I⊔actualMatrixIdealClosedGroup D J=⊤:=by
  let J:=LinearMap.BilinForm.orthogonal (actualMatrixGroupAveragedBilinear D μ) I
  have hC: I⊔J=⊤:=(actualMatrixAveragedForm_orthogonal_compl D μ I).sup_eq_top
  have hE:=actualMatrixIdealExpGroup_sup_commuting D
    (fun x hx y hy=>actualMatrixAveragedForm_orthogonal_ideals_commute D μ hI hx hy)
  change actualMatrixIdealExpGroup D (I⊔J)=_ at hE
  rw [hC,actualMatrixIdealExpGroup_top D] at hE
  apply top_le_iff.mp
  rw [hE]
  exact sup_le_sup (Subgroup.le_topologicalClosure _) (Subgroup.le_topologicalClosure _)

theorem actualTwoCommutingSubgroups_product_mem {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] {H K:Subgroup G}
    (hc:∀ h∈H,∀ k∈K,Commute h k) {g:G} (hg:g∈H⊔K):
    ∃ h∈H,∃ k∈K,g=h*k:=by
  let S:Subgroup G:=
    {carrier:={g|∃ h∈H,∃ k∈K,g=h*k}
     one_mem':=⟨1,H.one_mem,1,K.one_mem,by simp⟩
     mul_mem':=by
       rintro a b ⟨h,hh,k,hk,rfl⟩ ⟨h',hh',k',hk',rfl⟩
       refine ⟨h*h',H.mul_mem hh hh',k*k',K.mul_mem hk hk',?_⟩
       calc
         h*k*(h'*k')=h*(k*h')*k':=by group
         _=h*(h'*k)*k':=by rw [(hc h' hh' k hk).eq]
         _=h*h'*(k*k'):=by group
     inv_mem':=by
       rintro a ⟨h,hh,k,hk,rfl⟩
       refine ⟨h⁻¹,H.inv_mem hh,k⁻¹,K.inv_mem hk,?_⟩
       rw [mul_inv_rev]
       exact ((hc h hh k hk).inv_left.inv_right).eq.symm}
  have hHS:H≤S:=fun {h} hh=>⟨h,hh,1,K.one_mem,by simp⟩
  have hKS:K≤S:=fun {k} hk=>⟨1,H.one_mem,k,hk,by simp⟩
  exact (sup_le hHS hKS) hg

theorem actualMatrixIdealClosedGroup_split_product {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [ConnectedSpace G]
    (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) [IsProbabilityMeasure μ] [IsOpenPosMeasure μ] [IsMulLeftInvariant μ]
    {I:Submodule ℝ (actualMatrixGroupDirections D)} (hI:ActualMatrixLieIdeal D I):
    let J:=LinearMap.BilinForm.orthogonal (actualMatrixGroupAveragedBilinear D μ) I
    ∀ g:G,∃ h∈actualMatrixIdealClosedGroup D I,∃ k∈actualMatrixIdealClosedGroup D J,g=h*k:=by
  dsimp
  intro g
  apply actualTwoCommutingSubgroups_product_mem
    (fun h hh k hk=>actualMatrixIdealClosedGroups_commute D
      (fun x hx y hy=>actualMatrixAveragedForm_orthogonal_ideals_commute D μ hI hx hy) hh hk)
  rw [actualMatrixIdealClosedGroup_split_generates D μ hI]
  exact Subgroup.mem_top g

theorem actualMatrixIdealClosedGroup_split_intersectionCentral {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [ConnectedSpace G]
    (D:ActualFiniteMatrixEmbedding G)
    (μ:Measure G) [IsProbabilityMeasure μ] [IsOpenPosMeasure μ] [IsMulLeftInvariant μ]
    {I:Submodule ℝ (actualMatrixGroupDirections D)} (hI:ActualMatrixLieIdeal D I)
    {a:G} (ha:a∈actualMatrixIdealClosedGroup D I)
    (ha':a∈actualMatrixIdealClosedGroup D (LinearMap.BilinForm.orthogonal (actualMatrixGroupAveragedBilinear D μ) I)):
    ∀ g:G,Commute a g:=by
  intro g
  obtain ⟨h,hh,k,hk,rfl⟩:=actualMatrixIdealClosedGroup_split_product D μ hI g
  have hC:∀ x∈I,∀ y∈LinearMap.BilinForm.orthogonal (actualMatrixGroupAveragedBilinear D μ) I,
      actualMatrixGroupBracket D x y=0:=
    fun x hx y hy=>actualMatrixAveragedForm_orthogonal_ideals_commute D μ hI hx hy
  have hc1:Commute a h:=(actualMatrixIdealClosedGroups_commute D hC hh ha').symm
  have hc2:Commute a k:=actualMatrixIdealClosedGroups_commute D hC ha hk
  exact hc1.mul_right hc2

end
end HomogeneousRanders
