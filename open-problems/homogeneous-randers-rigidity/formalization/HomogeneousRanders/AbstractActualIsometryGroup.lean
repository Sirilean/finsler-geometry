import HomogeneousRanders.AbstractActualCompactUnitBundle

/-! Actual isometries of the genuine abstract Finsler atlas
form a group of homeomorphisms. Composition is proved on
genuine chart coordinates using the chain rule and real norm
preservation, not assumed for an unrelated abstract group. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)

set_option linter.unusedVariables false in
theorem abstractAtlasIsometryCompCoordinate
    (D E : AbstractAtlasIsometry A) (i j k : I)
    (q : Vec (Fin n)) (hq : q∈(A.chart i).target)
    (hj : E.base ((A.chart i).symm q)∈(A.chart j).source)
    (hk : D.base (E.base ((A.chart i).symm q))∈(A.chart k).source) :
    abstractIsometryCoordinateMap A (E.base.trans D.base) i k=ᶠ[nhds q]
      (abstractIsometryCoordinateMap A D.base j k ∘ abstractIsometryCoordinateMap A E.base i j) := by
  filter_upwards [abstractIsometryCoordinateNear A E.base i j q hq hj] with r hr
  change A.chart k (D.base (E.base ((A.chart i).symm r)))=
    A.chart k (D.base ((A.chart j).symm (A.chart j (E.base ((A.chart i).symm r)))))
  rw [(A.chart j).left_inv hr.2]

theorem abstractAtlasSmoothMapComp
    (D E : M≃ₜ M) (hD : AbstractAtlasSmoothMap A D) (hE : AbstractAtlasSmoothMap A E) :
    AbstractAtlasSmoothMap A (E.trans D) := by
  intro i k q hq hk
  obtain ⟨j,hj⟩ := A.cover (E ((A.chart i).symm q))
  let f := abstractIsometryCoordinateMap A E i j
  let g := abstractIsometryCoordinateMap A D j k
  have hf := hE i j q hq hj
  have hg := hD j k (f q) ((A.chart j).map_source hj)
    (by
      change D ((A.chart j).symm (A.chart j (E ((A.chart i).symm q))))∈(A.chart k).source
      rw [(A.chart j).left_inv hj]
      exact hk)
  have he : abstractIsometryCoordinateMap A (E.trans D) i k=ᶠ[nhds q](g∘f) := by
    filter_upwards [abstractIsometryCoordinateNear A E i j q hq hj] with r hr
    change A.chart k (D (E ((A.chart i).symm r)))=
      A.chart k (D ((A.chart j).symm (A.chart j (E ((A.chart i).symm r)))))
    rw [(A.chart j).left_inv hr.2]
  exact (hg.comp q hf).congr_of_eventuallyEq he

def abstractAtlasIsometryComp (D E : AbstractAtlasIsometry A) : AbstractAtlasIsometry A where
  base := E.base.trans D.base
  smoothF := abstractAtlasSmoothMapComp A D.base E.base D.smoothF E.smoothF
  smoothInv := abstractAtlasSmoothMapComp A E.base.symm D.base.symm E.smoothInv D.smoothInv
  normPreserving := by
    intro i k q w hq hk
    obtain ⟨j,hj⟩ := A.cover (E.base ((A.chart i).symm q))
    let f := abstractIsometryCoordinateMap A E.base i j
    let g := abstractIsometryCoordinateMap A D.base j k
    have hf := E.smoothF i j q hq hj
    have hfj : f q∈(A.chart j).target := (A.chart j).map_source hj
    have hgk : D.base ((A.chart j).symm (f q))∈(A.chart k).source := by
      change D.base ((A.chart j).symm (A.chart j (E.base ((A.chart i).symm q))))∈(A.chart k).source
      rw [(A.chart j).left_inv hj]
      exact hk
    have hg := D.smoothF j k (f q) hfj hgk
    have he := abstractAtlasIsometryCompCoordinate A D E i j k q hq hj hk
    have hd := ((hg.differentiableAt (by simp)).hasFDerivAt.comp q
      (hf.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [he.eq_of_nhds,he.fderiv_eq,hd,ContinuousLinearMap.comp_apply]
    change A.norm k (g (f q)) (fderiv ℝ g (f q) (fderiv ℝ f q w))=A.norm i q w
    rw [D.normPreserving j k (f q) _ hfj hgk,E.normPreserving i j q w hq hj]

/- The pinned Mathlib has no group instance for self-homeomorphisms.
   Composition is the multiplication in the existing isometry subgroup,
   with the right factor acting first. -/
instance abstractHomeomorphCompositionGroup (X : Type*) [TopologicalSpace X] :
    Group (X≃ₜ X) where
  mul := fun D E=>E.trans D
  one := Homeomorph.refl X
  inv := Homeomorph.symm
  mul_assoc := by
    intro D E F
    apply Homeomorph.ext
    intro x
    rfl
  one_mul := by
    intro D
    apply Homeomorph.ext
    intro x
    rfl
  mul_one := by
    intro D
    apply Homeomorph.ext
    intro x
    rfl
  inv_mul_cancel := by
    intro D
    apply Homeomorph.ext
    intro x
    exact D.symm_apply_apply x

def abstractAtlasIsometrySubgroup : Subgroup (M≃ₜ M) where
  carrier := {D | ∃ E : AbstractAtlasIsometry A,E.base=D}
  one_mem' := ⟨abstractAtlasIdentityIsometry A,rfl⟩
  mul_mem' := by
    rintro D E ⟨d,rfl⟩ ⟨e,rfl⟩
    exact ⟨abstractAtlasIsometryComp A d e,rfl⟩
  inv_mem' := by
    rintro D ⟨d,rfl⟩
    exact ⟨abstractAtlasIsometryInverse A d,rfl⟩

abbrev AbstractActualIsometryGroup := abstractAtlasIsometrySubgroup A

def abstractActualIsometryRepresentative (D : AbstractActualIsometryGroup A) : AbstractAtlasIsometry A :=
  Classical.choose D.property

theorem abstractActualIsometryRepresentativeBase (D : AbstractActualIsometryGroup A) :
    (abstractActualIsometryRepresentative A D).base=D.val := Classical.choose_spec D.property

set_option linter.unusedSectionVars false in
theorem abstractAtlasIsometryBaseInjective :
    Injective (AbstractAtlasIsometry.base (A:=A)) := by
  intro D E h
  cases D
  cases E
  cases h
  rfl

instance abstractActualIsometryGroupMulAction : MulAction (AbstractActualIsometryGroup A) M where
  smul := fun D x=>D.val x
  one_smul := by intro x;rfl
  mul_smul := by intro D E x;rfl

instance abstractActualIsometryGroupFaithful : FaithfulSMul (AbstractActualIsometryGroup A) M where
  eq_of_smul_eq_smul := by
    intro D E h
    apply Subtype.ext
    ext x
    exact h x

end
end HomogeneousRanders
