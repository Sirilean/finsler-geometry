import HomogeneousRanders.ActualSphereActionMatrixTranslatedChart
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-! Assemble the actual closed subgroup charts into the
Mathlib smooth manifold and Lie group structures. Smoothness
of the group operations follows directly from the ambient
exponential product chart, not an assumed Lie group theorem. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold

theorem actualMatrixGroupExp_inverse_value {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (D:ActualFiniteMatrixEmbedding G)
    (x:actualMatrixGroupDirections D):
    (D.φ ((actualMatrixGroupExp D x)⁻¹)).val=NormedSpace.exp ℝ (-x.val):=by
  have h: NormedSpace.exp ℝ x.val * NormedSpace.exp ℝ (-x.val)=1:=by
    rw [←NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl x.val))]
    simp
  let u:=D.φ (actualMatrixGroupExp D x)
  have hu:u.val*NormedSpace.exp ℝ (-x.val)=1:=by
    simpa [u,actualMatrixGroupExp_value] using h
  change (D.φ ((actualMatrixGroupExp D x)⁻¹)).val=_
  rw [map_inv]
  change (u⁻¹).val=_
  calc
    (u⁻¹).val=(u⁻¹).val*1:=by simp
    _=(u⁻¹).val*(u.val*NormedSpace.exp ℝ (-x.val)):=by rw [hu]
    _=NormedSpace.exp ℝ (-x.val):=by rw [←mul_assoc,Units.inv_mul,one_mul]

variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem actualMatrixGroup_isManifold (D:ActualFiniteMatrixEmbedding G)
    (C:ActualMatrixGroupChartDatum D):
    letI:=actualMatrixGroupChartedSpace D C
    IsManifold (𝓘(ℝ,actualMatrixGroupDirections D)) ∞ G:=by
  letI:=actualMatrixGroupChartedSpace D C
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change e∈Set.range (actualMatrixGroupTranslatedChart D C) at he
  change e'∈Set.range (actualMatrixGroupTranslatedChart D C) at he'
  obtain ⟨a,rfl⟩:=he
  obtain ⟨b,rfl⟩:=he'
  simpa only [mfld_simps] using actualMatrixGroupTranslatedTransition_smooth D C a b

theorem actualMatrixGroup_multiplication_chart_apply (D:ActualFiniteMatrixEmbedding G)
    (C:ActualMatrixGroupChartDatum D) (a b c:G)
    (z:actualMatrixGroupDirections D×actualMatrixGroupDirections D):
    actualMatrixGroupTranslatedChart D C c
      ((actualMatrixGroupTranslatedChart D C a).symm z.1*
        (actualMatrixGroupTranslatedChart D C b).symm z.2)=
      (C.e.symm (((D.φ c)⁻¹).val*
        (((D.φ a).val*NormedSpace.exp ℝ z.1.val)*
          ((D.φ b).val*NormedSpace.exp ℝ z.2.val)))).1:=by
  rw [actualMatrixGroupTranslatedChart_apply,actualMatrixGroupTranslatedChart_symm_apply,
    actualMatrixGroupTranslatedChart_symm_apply]
  simp only [map_mul,map_inv,Units.val_mul,actualMatrixGroupExp_value]

theorem actualMatrixGroup_inversion_chart_apply (D:ActualFiniteMatrixEmbedding G)
    (C:ActualMatrixGroupChartDatum D) (a b:G) (x:actualMatrixGroupDirections D):
    actualMatrixGroupTranslatedChart D C b ((actualMatrixGroupTranslatedChart D C a).symm x)⁻¹=
      (C.e.symm (((D.φ b)⁻¹).val*
        (NormedSpace.exp ℝ (-x.val)*((D.φ a)⁻¹).val))).1:=by
  rw [actualMatrixGroupTranslatedChart_apply,actualMatrixGroupTranslatedChart_symm_apply,mul_inv_rev]
  simp only [map_mul,map_inv,Units.val_mul]
  have h := actualMatrixGroupExp_inverse_value D x
  rw [map_inv] at h
  rw [h]

theorem actualMatrixGroup_multiplication_chart_smooth (D:ActualFiniteMatrixEmbedding G)
    (C:ActualMatrixGroupChartDatum D) (a b c:G)
    (x y:actualMatrixGroupDirections D)
    (h: (actualMatrixGroupTranslatedChart D C a).symm x*
        (actualMatrixGroupTranslatedChart D C b).symm y∈
          (actualMatrixGroupTranslatedChart D C c).source):
    ContDiffAt ℝ ∞ (fun z:actualMatrixGroupDirections D×actualMatrixGroupDirections D=>
      actualMatrixGroupTranslatedChart D C c
        ((actualMatrixGroupTranslatedChart D C a).symm z.1*
          (actualMatrixGroupTranslatedChart D C b).symm z.2)) (x,y):=by
  rw [actualMatrixGroupTranslatedChart_source,actualMatrixGroupTranslatedChart_symm_apply,
    actualMatrixGroupTranslatedChart_symm_apply] at h
  obtain ⟨p,hp,hpEq⟩:=h
  have hxy:C.e p=((D.φ c)⁻¹).val*
    (((D.φ a).val*NormedSpace.exp ℝ x.val)*((D.φ b).val*NormedSpace.exp ℝ y.val)):=by
    rw [hpEq]
    simp only [map_mul,map_inv,Units.val_mul,actualMatrixGroupExp_value]
  have hs:=actualMatrixSubgroup_chartMultiplication_smooth C.e C.U C.smoothInverse
    (D.φ a) (D.φ b) (D.φ c) x y p hp hxy
  convert hs using 1
  funext z
  exact actualMatrixGroup_multiplication_chart_apply D C a b c z

theorem actualMatrixGroup_inversion_chart_smooth (D:ActualFiniteMatrixEmbedding G)
    (C:ActualMatrixGroupChartDatum D) (a b:G)
    (x:actualMatrixGroupDirections D)
    (h: ((actualMatrixGroupTranslatedChart D C a).symm x)⁻¹∈
          (actualMatrixGroupTranslatedChart D C b).source):
    ContDiffAt ℝ ∞ (fun z:actualMatrixGroupDirections D=>
      actualMatrixGroupTranslatedChart D C b ((actualMatrixGroupTranslatedChart D C a).symm z)⁻¹) x:=by
  rw [actualMatrixGroupTranslatedChart_source,actualMatrixGroupTranslatedChart_symm_apply,mul_inv_rev] at h
  obtain ⟨p,hp,hpEq⟩:=h
  have hxy:C.e p=((D.φ b)⁻¹).val*
      (NormedSpace.exp ℝ (-x.val)*((D.φ a)⁻¹).val):=by
    rw [hpEq]
    simp only [map_mul,Units.val_mul]
    rw [actualMatrixGroupExp_inverse_value,map_inv,map_inv]
  have hs:=actualMatrixSubgroup_chartInversion_smooth C.e C.U C.smoothInverse
    (D.φ a) (D.φ b) x p hp hxy
  convert hs using 1
  funext z
  exact actualMatrixGroup_inversion_chart_apply D C a b z

theorem actualMatrixGroup_contMDiffMul (D:ActualFiniteMatrixEmbedding G)
    (C:ActualMatrixGroupChartDatum D):
    letI:=actualMatrixGroupChartedSpace D C
    ContMDiffMul (𝓘(ℝ,actualMatrixGroupDirections D)) ∞ G:=by
  letI:=actualMatrixGroupChartedSpace D C
  letI:=actualMatrixGroup_isManifold D C
  refine ⟨?_⟩
  rintro ⟨a,b⟩
  rw [contMDiffAt_iff]
  refine ⟨continuous_mul.continuousAt,?_⟩
  let x:=actualMatrixGroupTranslatedChart D C a a
  let y:=actualMatrixGroupTranslatedChart D C b b
  have ha:(actualMatrixGroupTranslatedChart D C a).symm x=a:=
    (actualMatrixGroupTranslatedChart D C a).left_inv (actualMatrixGroupTranslatedChart_self D C a)
  have hb:(actualMatrixGroupTranslatedChart D C b).symm y=b:=
    (actualMatrixGroupTranslatedChart D C b).left_inv (actualMatrixGroupTranslatedChart_self D C b)
  have h:(actualMatrixGroupTranslatedChart D C a).symm x*
      (actualMatrixGroupTranslatedChart D C b).symm y∈
        (actualMatrixGroupTranslatedChart D C (a*b)).source:=by
    rw [ha,hb]
    exact actualMatrixGroupTranslatedChart_self D C (a*b)
  have hs:=actualMatrixGroup_multiplication_chart_smooth D C a b (a*b) x y h
  exact hs.contDiffWithinAt

theorem actualMatrixGroup_lieGroup (D:ActualFiniteMatrixEmbedding G)
    (C:ActualMatrixGroupChartDatum D):
    letI:=actualMatrixGroupChartedSpace D C
    LieGroup (𝓘(ℝ,actualMatrixGroupDirections D)) ∞ G:=by
  letI:=actualMatrixGroupChartedSpace D C
  letI:=actualMatrixGroup_contMDiffMul D C
  refine ⟨?_⟩
  intro a
  rw [contMDiffAt_iff]
  refine ⟨continuous_inv.continuousAt,?_⟩
  let x:=actualMatrixGroupTranslatedChart D C a a
  have ha:(actualMatrixGroupTranslatedChart D C a).symm x=a:=
    (actualMatrixGroupTranslatedChart D C a).left_inv (actualMatrixGroupTranslatedChart_self D C a)
  have h:((actualMatrixGroupTranslatedChart D C a).symm x)⁻¹∈
      (actualMatrixGroupTranslatedChart D C a⁻¹).source:=by
    rw [ha]
    exact actualMatrixGroupTranslatedChart_self D C a⁻¹
  exact (actualMatrixGroup_inversion_chart_smooth D C a a⁻¹ x h).contDiffWithinAt

end
end HomogeneousRanders
