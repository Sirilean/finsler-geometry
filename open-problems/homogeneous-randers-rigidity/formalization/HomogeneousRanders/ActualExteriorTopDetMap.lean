import HomogeneousRanders.ActualContactTopExteriorExpansion

/-! An arbitrary vector-valued alternating top form, including
the exterior product itself, transforms by the ordinary determinant.
The proof extends the scalar basis-determinant formula directly
using the public basis-extensionality principle. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators

theorem actualAlternatingTopMapBasis
    {M E : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup E] [Module ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ M) (f : M [⋀^ι]→ₗ[ℝ] E) (v : ι→M) :
    f v=b.det v • f b := by
  let F := (LinearMap.id : ℝ→ₗ[ℝ]ℝ).smulRight (f b)
  let g := F.compAlternatingMap b.det
  have he : f=g := by
    apply Module.Basis.ext_alternating b
    intro i hi
    let σ : Equiv.Perm ι := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
    change f (b ∘ σ)=g (b ∘ σ)
    simp [g,F,AlternatingMap.map_perm,Module.Basis.det_self]
  rw [he]
  simp [g,F,Module.Basis.det_self]

theorem actualExteriorTopDetMap
    {M : Type*} [AddCommGroup M] [Module ℝ M] {k : ℕ}
    (b : Module.Basis (Fin k) ℝ M) (A : M→ₗ[ℝ]M) :
    ExteriorAlgebra.ιMulti ℝ k (A ∘ b)=
      LinearMap.det A • ExteriorAlgebra.ιMulti ℝ k b := by
  rw [actualAlternatingTopMapBasis b,Module.Basis.det_comp,Module.Basis.det_self,mul_one]

end
end HomogeneousRanders
