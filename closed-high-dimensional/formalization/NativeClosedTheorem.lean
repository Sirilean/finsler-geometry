import NativeClosedLocalLawReduction
import HomogeneousNativeRadicalLocalLaws

noncomputable section
namespace Landsberg.Uniform
open Landsberg.Canonical Landsberg.CompactBerwald
open scoped Manifold

variable {M V : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [ChartedSpace V M] [IsManifold (𝓘(ℝ,V)) 2 M]
local notation "TM" => TangentBundle (𝓘(ℝ,V)) M

/-- A regular smooth Landsberg energy on a compact manifold without
boundary of dimension at least four is Berwald. The full slit is used;
no reversibility or analytic regularity is assumed. -/
theorem closed_smooth_landsberg_is_berwald
    (E : TM → ℝ) (hE : RegularGlobalFinslerEnergy E)
    (hL : GlobalLandsbergOnAtlas E) (hDim : 4 ≤ Module.finrank ℝ V) :
    GlobalBerwaldOnAtlas E := by
  apply closed_smooth_landsberg_is_berwald_of_local_radical_laws E hE hL hDim
  intro i x y q hy _ _ hPos _ hCap
  exact native_radical_local_Cartan_laws (hE i).1 (hE i).2 (hL i)
    (Module.finBasis ℝ V) x q (fun _ hw => ⟨hy.1,hw⟩) hCap hPos

#print axioms closed_smooth_landsberg_is_berwald
end Landsberg.Uniform
