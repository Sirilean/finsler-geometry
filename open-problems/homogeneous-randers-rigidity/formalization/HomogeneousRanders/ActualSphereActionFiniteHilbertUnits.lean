import HomogeneousRanders.ActualSphereActionRegularHilbertRepresentation
import Mathlib.Topology.Algebra.Constructions

/-! A finite-dimensional invariant Hilbert subspace carries a
continuous representation in the units of its endomorphism
algebra. Strong continuity implies operator-norm continuity
in finite dimension by an actual finite-basis expansion. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped BigOperators

variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem actualFiniteEndomorphism_continuous {X:Type*} [TopologicalSpace X]
    (L:X→V→L[ℝ]V) (hL:∀ v:V,Continuous fun x=>L x v):Continuous L:=by
  let b:=Module.finBasis ℝ V
  let C:=fun i=>(b.coord i).toContinuousLinearMap
  have he:∀ x:X,L x=∑ i,(C i).smulRight (L x (b i)):=by
    intro x
    ext v
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply]
    have H:=congrArg (L x) (b.sum_repr v)
    rw [map_sum] at H
    simpa [C,Module.Basis.coord_apply,map_smul] using H.symm
  rw [funext he]
  exact continuous_finset_sum _ fun i _ => ((ContinuousLinearMap.smulRightL ℝ V V) (C i)).continuous.comp (hL (b i))

section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def actualHilbertIsometryUnits (ρ:G→*(E≃ₗᵢ[ℝ]E)):G→*(E→L[ℝ]E)ˣ where
  toFun g:=
    {val:=(ρ g).toContinuousLinearEquiv.toContinuousLinearMap
     inv:=(ρ g⁻¹).toContinuousLinearEquiv.toContinuousLinearMap
     val_inv:=by ext v;change ρ g (ρ g⁻¹ v)=v;rw [map_inv];exact (ρ g).apply_symm_apply v
     inv_val:=by ext v;change ρ g⁻¹ (ρ g v)=v;rw [map_inv];exact (ρ g).symm_apply_apply v}
  map_one':=by apply Units.ext;ext v;change ρ 1 v=v;rw [map_one];rfl
  map_mul':=by intro a b;apply Units.ext;ext v;change ρ (a*b) v=ρ a (ρ b v);rw [map_mul];rfl

end

theorem actualHilbertIsometryUnits_continuous {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [FiniteDimensional ℝ E]
    (ρ:G→*(E≃ₗᵢ[ℝ]E)) (hρ:∀ v:E,Continuous fun g:G=>ρ g v):
    Continuous (actualHilbertIsometryUnits ρ):=by
  apply Units.continuous_iff.mpr
  have h:Continuous (fun g:G=>(ρ g).toContinuousLinearEquiv.toContinuousLinearMap):=
    actualFiniteEndomorphism_continuous _ hρ
  exact ⟨h,h.comp continuous_inv⟩

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem actualCompactEigenUnits_continuous
    (ρ:G→*(E≃ₗᵢ[ℝ]E)) (hρ:∀ v:E,Continuous fun g:G=>ρ g v)
    (T:E→L[ℝ]E) (hComm:∀ g x,T (ρ g x)=ρ g (T x))
    («λ»:ℝ) («hλ»:«λ»≠0) (hT:IsCompactOperator T):
    Continuous (actualHilbertIsometryUnits (actualCompactEigenRepresentation ρ T hComm «λ»)):=by
  let V:=actualCompactEigenSubspace T «λ»
  letI:CompleteSpace V:=(actualCompactEigenSubspace_closed T «λ»).completeSpace_coe
  letI:FiniteDimensional ℝ V:=actualCompactEigenSubspace_finite T hT «λ» «hλ»
  apply actualHilbertIsometryUnits_continuous
  intro v
  exact (hρ v.val).subtype_mk _

end
end HomogeneousRanders
