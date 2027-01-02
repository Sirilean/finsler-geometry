import HomogeneousRanders.ActualSphereActionMatrixGroupLocalChart
import Mathlib.Geometry.Manifold.ChartedSpace

/-! Actual translated charts for the closed subgroup. Their
coordinate changes are smooth by the ambient exponential-product
inverse theorem; no smooth group structure is assumed. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff

variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

def actualMatrixLeftTranslation (a:G):G≃ₜG where
  toFun:=fun x=>a⁻¹*x
  invFun:=fun x=>a*x
  left_inv:=fun x=>by simp
  right_inv:=fun x=>by simp
  continuous_toFun:=continuous_const.mul continuous_id
  continuous_invFun:=continuous_const.mul continuous_id

def actualMatrixGroupTranslatedChart (D:ActualFiniteMatrixEmbedding G)
    (C:ActualMatrixGroupChartDatum D) (a:G):
    OpenPartialHomeomorph G (actualMatrixGroupDirections D):=
  (actualMatrixLeftTranslation a).toOpenPartialHomeomorph.trans (actualMatrixGroupChart.{_,_,0} D C)

theorem actualMatrixGroupTranslatedChart_apply (D:ActualFiniteMatrixEmbedding G)
    (C:ActualMatrixGroupChartDatum D) (a g:G):
    actualMatrixGroupTranslatedChart D C a g=(C.e.symm (D.φ (a⁻¹*g)).val).1:=rfl

theorem actualMatrixGroupTranslatedChart_symm_apply (D:ActualFiniteMatrixEmbedding G)
    (C:ActualMatrixGroupChartDatum D) (a:G) (l:actualMatrixGroupDirections D):
    (actualMatrixGroupTranslatedChart D C a).symm l=a*(actualMatrixGroupExp D l):=rfl

theorem actualMatrixGroupTranslatedChart_source (D:ActualFiniteMatrixEmbedding G)
    (C:ActualMatrixGroupChartDatum D) (a g:G):
    g∈(actualMatrixGroupTranslatedChart D C a).source ↔
      (D.φ (a⁻¹*g)).val∈C.e '' C.U:=by
  change (g∈Set.univ ∧ (D.φ (a⁻¹*g)).val∈C.e '' C.U)↔_
  exact and_iff_right (Set.mem_univ g)

theorem actualMatrixGroupTranslatedChart_self (D:ActualFiniteMatrixEmbedding G)
    (C:ActualMatrixGroupChartDatum D) (a:G):
    a∈(actualMatrixGroupTranslatedChart D C a).source:=by
  rw [actualMatrixGroupTranslatedChart_source, inv_mul_cancel]
  exact actualMatrixGroupChart_one.{_,_,0} D C

def actualMatrixGroupChartedSpace (D:ActualFiniteMatrixEmbedding G)
    (C:ActualMatrixGroupChartDatum D):
    ChartedSpace (actualMatrixGroupDirections D) G where
  atlas:=Set.range (actualMatrixGroupTranslatedChart D C)
  chartAt:=actualMatrixGroupTranslatedChart D C
  mem_chart_source:=actualMatrixGroupTranslatedChart_self D C
  chart_mem_atlas:=fun a=>⟨a,rfl⟩

theorem actualMatrixGroupTranslatedTransition_apply (D:ActualFiniteMatrixEmbedding G)
    (C:ActualMatrixGroupChartDatum D) (a b:G) (x:actualMatrixGroupDirections D):
    ((actualMatrixGroupTranslatedChart D C a).symm.trans
      (actualMatrixGroupTranslatedChart D C b)) x=
      (C.e.symm ((D.φ b⁻¹).val*((D.φ a).val*NormedSpace.exp ℝ x.val))).1:=by
  change actualMatrixGroupTranslatedChart D C b
    ((actualMatrixGroupTranslatedChart D C a).symm x)=_
  rw [actualMatrixGroupTranslatedChart_apply,actualMatrixGroupTranslatedChart_symm_apply]
  simp only [map_mul,Units.val_mul,actualMatrixGroupExp_value]

theorem actualMatrixGroupTranslatedTransition_smooth (D:ActualFiniteMatrixEmbedding G)
    (C:ActualMatrixGroupChartDatum D) (a b:G):
    ContDiffOn ℝ ∞ ((actualMatrixGroupTranslatedChart D C a).symm.trans
      (actualMatrixGroupTranslatedChart D C b))
      ((actualMatrixGroupTranslatedChart D C a).symm.trans
      (actualMatrixGroupTranslatedChart D C b)).source:=by
  intro x hx
  have hb: (actualMatrixGroupTranslatedChart D C a).symm x∈
      (actualMatrixGroupTranslatedChart D C b).source:=hx.2
  rw [actualMatrixGroupTranslatedChart_source,actualMatrixGroupTranslatedChart_symm_apply] at hb
  obtain ⟨p,hp,hpx⟩:=hb
  have hxy: C.e p=((D.φ b)⁻¹).val*((D.φ a).val*NormedSpace.exp ℝ x.val):=by
    rw [hpx]
    simp only [map_mul,map_inv,Units.val_mul,actualMatrixGroupExp_value]
  have h:=actualMatrixSubgroup_chartTransition_smooth C.e C.forward C.U C.smoothInverse
    (D.φ a) (D.φ b) x p hp hxy
  convert h.contDiffWithinAt using 1
  funext l
  rw [actualMatrixGroupTranslatedTransition_apply,map_inv]

end
end HomogeneousRanders
