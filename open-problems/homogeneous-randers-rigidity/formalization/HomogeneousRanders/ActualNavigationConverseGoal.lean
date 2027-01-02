import HomogeneousRanders.ActualRoundSphereAtlas
import HomogeneousRanders.ActualNavigationCurvatureConverse
import HomogeneousRanders.Goals

/-! The exact original navigation-converse statement has no
atlas premise. Use the independently constructed genuine
smooth stereographic atlas, the explicit orthogonal centralizer
transitivity, and the actual canonical curvature computation. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem actualNavigationConverseGoal : NavigationConverseGoal := by
  intro m hm F A b hA hb hb0 hb1 hNav
  exact ⟨actualNavigationHomogeneous F A b hA hb hNav,
    actualNavigationConverseConstantFlag F A b hA hb hNav (actualRoundSphereAtlas m)⟩

end
end HomogeneousRanders
