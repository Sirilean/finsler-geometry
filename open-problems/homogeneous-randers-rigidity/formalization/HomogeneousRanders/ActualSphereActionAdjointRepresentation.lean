import HomogeneousRanders.ActualSphereActionMatrixAdjoint

/-! Actual adjoint representation on the finite-dimensional
exponential direction space, pulled back to the original
compact isometry group through its faithful representation. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
variable {G:Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

def actualMatrixGroupAd (D:ActualFiniteMatrixEmbedding G) (g:G):
    actualMatrixGroupDirections D→ₗ[ℝ]actualMatrixGroupDirections D:=
  actualMatrixAdjointLinear D.φ.range (actualFiniteMatrixEmbedding_valueClosed D)
    ⟨D.φ g,⟨g,rfl⟩⟩

theorem actualMatrixGroupAd_apply (D:ActualFiniteMatrixEmbedding G) (g:G)
    (x:actualMatrixGroupDirections D):
    (actualMatrixGroupAd D g x).val=(D.φ g).val*x.val*((D.φ g)⁻¹).val:=rfl

theorem actualMatrixGroupAd_mul (D:ActualFiniteMatrixEmbedding G) (g h:G):
    actualMatrixGroupAd D (g*h)=(actualMatrixGroupAd D g).comp (actualMatrixGroupAd D h):=by
  have hmul:(⟨D.φ (g*h),⟨g*h,rfl⟩⟩:D.φ.range)=
      ⟨D.φ g,⟨g,rfl⟩⟩*⟨D.φ h,⟨h,rfl⟩⟩:=Subtype.ext (map_mul _ _ _)
  unfold actualMatrixGroupAd
  rw [hmul,actualMatrixAdjointLinear_mul]

theorem actualMatrixGroupAd_one (D:ActualFiniteMatrixEmbedding G):
    actualMatrixGroupAd D (1:G)=LinearMap.id:=by
  have h1:(⟨D.φ (1:G),⟨1,rfl⟩⟩:D.φ.range)=1:=Subtype.ext (map_one _)
  unfold actualMatrixGroupAd
  rw [h1,actualMatrixAdjointLinear_one]

theorem actualMatrixGroupAd_inv_cancel (D:ActualFiniteMatrixEmbedding G) (g:G)
    (x:actualMatrixGroupDirections D):
    actualMatrixGroupAd D g⁻¹ (actualMatrixGroupAd D g x)=x:=by
  change ((actualMatrixGroupAd D g⁻¹).comp (actualMatrixGroupAd D g)) x=x
  rw [←actualMatrixGroupAd_mul,inv_mul_cancel,actualMatrixGroupAd_one]
  rfl

theorem actualMatrixGroupAd_injective (D:ActualFiniteMatrixEmbedding G) (g:G):
    Function.Injective (actualMatrixGroupAd D g):=by
  intro x y h
  have he:=congrArg (actualMatrixGroupAd D g⁻¹) h
  simpa [actualMatrixGroupAd_inv_cancel] using he

theorem actualMatrixGroupAd_continuous (D:ActualFiniteMatrixEmbedding G)
    (x:actualMatrixGroupDirections D):Continuous (fun g:G=>actualMatrixGroupAd D g x):=by
  apply continuous_induced_rng.2
  change Continuous (fun g:G=>(actualMatrixGroupAd D g x).val)
  simp only [actualMatrixGroupAd_apply]
  exact ((Units.continuous_val.comp D.continuousφ).mul continuous_const).mul
    (Units.continuous_val.comp (continuous_inv.comp D.continuousφ))

def actualMatrixGroupBracket (D:ActualFiniteMatrixEmbedding G)
    (x y:actualMatrixGroupDirections D):actualMatrixGroupDirections D:=
  ⟨x.val*y.val-y.val*x.val,
    actualMatrixIdentityDirections_bracket D.φ.range (actualFiniteMatrixEmbedding_valueClosed D) x y⟩

theorem actualMatrixGroupAd_exp_derivative (D:ActualFiniteMatrixEmbedding G)
    (x y:actualMatrixGroupDirections D):
    HasDerivAt (fun t:ℝ=>(actualMatrixGroupAd D (actualMatrixGroupExp D (t • x)) y).val)
      (actualMatrixGroupBracket D x y).val 0:=by
  have he:(fun t:ℝ=>(actualMatrixGroupAd D (actualMatrixGroupExp D (t • x)) y).val)=
      (fun t:ℝ=>NormedSpace.exp ℝ (t • x.val)*y.val*NormedSpace.exp ℝ (t • (-x.val))):=by
    funext t
    let u := D.φ (actualMatrixGroupExp D (t • x))
    have hu : u.val = NormedSpace.exp ℝ (t • x.val) := actualMatrixGroupExp_value D (t • x)
    have hi : u.val * NormedSpace.exp ℝ (t • (-x.val)) = 1 := by
      rw [hu, smul_neg, ← NormedSpace.exp_add_of_commute (Commute.refl _ |>.neg_right)]
      simp
    have hu' : (u⁻¹).val = NormedSpace.exp ℝ (t • (-x.val)) := by
      calc
        _ = (u⁻¹).val * 1 := by simp
        _ = (u⁻¹).val * (u.val * NormedSpace.exp ℝ (t • (-x.val))) := by rw [hi]
        _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]
    change u.val * y.val * (u⁻¹).val = _
    rw [hu, hu']
  rw [he]
  exact actualMatrixAdjoint_exp_derivative x.val y.val

end
end HomogeneousRanders
