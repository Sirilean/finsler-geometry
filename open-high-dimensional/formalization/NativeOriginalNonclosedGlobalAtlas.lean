import NativeOriginalLandsbergTheorem
import NativeOriginalNonclosedGlobalAtlasDomain

/-! The original nonclosed theorem on the actual Mathlib tangent-bundle atlas.
No compactness or completeness of the base manifold is needed. -/
namespace Landsberg.CompactBerwald
open scoped Manifold
variable {M : Type*} {V : Type} [TopologicalSpace M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [ChartedSpace V M] [IsManifold (𝓘(ℝ,V)) 2 M]

theorem native_original_nonclosed_global_landsberg_is_berwald
    (F : TangentBundle (𝓘(ℝ,V)) M → ℝ)
    (hF : RegularGlobalFinslerEnergy F)
    (hL : GlobalLandsbergOnAtlas F)
    (dim : 4 ≤ Module.finrank ℝ V) :
    GlobalBerwaldOnAtlas F := by
  intro i z hz a b c
  exact LandsbergNonclosed.Block3.original_landsberg_is_berwald
    (hF i).1 (hF i).2 (hL i) dim
    (native_original_fullSlitChart_full_fibre i) hz a b c

#check @native_original_nonclosed_global_landsberg_is_berwald
#print axioms native_original_nonclosed_global_landsberg_is_berwald
end Landsberg.CompactBerwald
