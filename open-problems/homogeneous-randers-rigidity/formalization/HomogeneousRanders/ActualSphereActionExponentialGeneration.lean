import HomogeneousRanders.ActualSphereActionCompactSimpleFactors
import Mathlib.Topology.Algebra.OpenSubgroup

/-! In the actual connected matrix Lie group, exponentials
generate the whole group, because the identity chart lies
in the exponential image. Exact addition and commutation
identities are transported through the faithful embedding. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology

section
variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

end

theorem actualMatrixGroupExp_neg {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (D:ActualFiniteMatrixEmbedding G)
    (x:actualMatrixGroupDirections D):
    actualMatrixGroupExp D (-x)=(actualMatrixGroupExp D x)⁻¹:=by
  apply D.injectiveφ
  apply Units.ext
  rw [actualMatrixGroupExp_value,actualMatrixGroupExp_inverse_value]
  rfl

theorem actualMatrixGroupExp_add_commute {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (D:ActualFiniteMatrixEmbedding G)
    (x y:actualMatrixGroupDirections D) (h:Commute x.val y.val):
    actualMatrixGroupExp D (x+y)=actualMatrixGroupExp D x*actualMatrixGroupExp D y:=by
  apply D.injectiveφ
  apply Units.ext
  simp only [actualMatrixGroupExp_value,map_mul,Units.val_mul]
  exact NormedSpace.exp_add_of_commute h

theorem actualMatrixGroupExp_commute {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (D:ActualFiniteMatrixEmbedding G)
    (x y:actualMatrixGroupDirections D) (h:Commute x.val y.val):
    Commute (actualMatrixGroupExp D x) (actualMatrixGroupExp D y):=by
  show actualMatrixGroupExp D x*actualMatrixGroupExp D y=
    actualMatrixGroupExp D y*actualMatrixGroupExp D x
  rw [←actualMatrixGroupExp_add_commute D x y h,add_comm,
    actualMatrixGroupExp_add_commute D y x h.symm]

theorem actualMatrixGroupExp_conjugation {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (D:ActualFiniteMatrixEmbedding G)
    (g:G) (x:actualMatrixGroupDirections D):
    g*actualMatrixGroupExp D x*g⁻¹=actualMatrixGroupExp D (actualMatrixGroupAd D g x):=by
  apply D.injectiveφ
  apply Units.ext
  simp only [map_mul,map_inv,Units.val_mul,actualMatrixGroupExp_value,actualMatrixGroupAd_apply]
  exact (NormedSpace.exp_units_conj ℝ (D.φ g) x.val).symm

theorem actualMatrixGroupAd_exp_fixed {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (D:ActualFiniteMatrixEmbedding G)
    (x y:actualMatrixGroupDirections D) (h:Commute x.val y.val):
    actualMatrixGroupAd D (actualMatrixGroupExp D x) y=y:=by
  apply Subtype.ext
  rw [actualMatrixGroupAd_apply,actualMatrixGroupExp_value,←map_inv,actualMatrixGroupExp_inverse_value]
  have hc:NormedSpace.exp ℝ x.val*y.val=y.val*NormedSpace.exp ℝ x.val:=(h.exp_left ℝ).eq
  rw [hc,mul_assoc,←NormedSpace.exp_add_of_commute ((Commute.refl x.val).neg_right)]
  simp [NormedSpace.exp_zero]

theorem actualMatrixGroupExp_range_identityNeighborhood {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (D:ActualFiniteMatrixEmbedding G):
    Set.range (actualMatrixGroupExp D)∈𝓝 (1:G):=by
  obtain ⟨C⟩:=actualMatrixGroupChartDatum_exists D
  let e:=actualMatrixGroupChart.{_,_,0} D C
  have h1:1∈e.source:=actualMatrixGroupChart_one.{_,_,0} D C
  apply Filter.mem_of_superset (e.open_source.mem_nhds h1)
  intro g hg
  exact ⟨e g,e.left_inv hg⟩

theorem actualMatrixGroupExp_generate {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ConnectedSpace G] (D:ActualFiniteMatrixEmbedding G):
    Subgroup.closure (Set.range (actualMatrixGroupExp D))=⊤:=by
  let H:=Subgroup.closure (Set.range (actualMatrixGroupExp D))
  have hN:(H:Set G)∈𝓝 (1:G):=
    Filter.mem_of_superset (actualMatrixGroupExp_range_identityNeighborhood D) Subgroup.subset_closure
  have hO:IsOpen (H:Set G):=H.isOpen_of_mem_nhds hN
  have hC:IsClosed (H:Set G):=H.isClosed_of_isOpen hO
  have he:(H:Set G)=Set.univ:=IsClopen.eq_univ ⟨hC,hO⟩ ⟨1,H.one_mem⟩
  ext g
  change g∈(H:Set G)↔g∈(Set.univ:Set G)
  rw [he]

end
end HomogeneousRanders
