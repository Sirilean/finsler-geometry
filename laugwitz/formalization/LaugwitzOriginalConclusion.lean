import Laugwitz.Paper.HighRankOriginalSphereClosure
import Laugwitz.Paper.LaugwitzFourOriginalConclusion
import Laugwitz.Paper.FrameCentroidFullRank
import Laugwitz.Paper.FrameActualRankTwoExclusion

open Set Metric Module ContinuousLinearMap Filter
open scoped ContDiff Matrix Matrix.Norms.L2Operator Manifold Topology

namespace Finsler.Paper
open ResidualGnomonicDiagonal

set_option maxHeartbeats 1400000 in
/-- The original Mao–Zhou argument for dimensions n≥5, on the same
developed cubic and same Hermitian frame throughout the proof. -/
theorem hessianEuclidean_quadratic_dimension_ge_five
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    (hd : 5 ≤ finrank ℝ E) (F : E → ℝ) (hF : ContDiffOn ℝ ∞ F (slitSpace E))
    (hFpos : ∀ x ≠ 0, 0 < F x)
    (hpos : ∀ x ∈ slitSpace E, ∀ v ≠ 0, 0 < hessianMetric F x v v)
    (hhom : ∀ {c : ℝ}, 0 < c → ∀ y, F (c • y) = c * F y)
    (hflat : HasFlatLeviCivitaConnectionOn (slitSpace E) (hessianMetric F)) :
    ∃ q : LinearMap.BilinForm ℝ E, (∀ u v, q u v = q v u) ∧
      (∀ v, v ≠ 0 → 0 < q v v) ∧ ∀ y, y ≠ 0 → F y ^ 2 = q y y := by
  have hB : 2 < finrank ℝ E := by omega
  let k := finrank ℝ E - 2
  have hk : 3 ≤ k := by dsimp [k]; omega
  have hDim : finrank ℝ E = k+2 := by dsimp [k]; omega
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  obtain ⟨b,hb⟩ := exists_ne (0 : E)
  have hDev := hessianEuclidean_developedCubic hB F hF hFpos hpos hhom hflat hb
  dsimp only at hDev
  rw [hDim] at hDev
  obtain ⟨Z,G,A,hZ,hG,hGZ,hZG,hNorm,hForm,hA,hT,hS,hR,hC,hEx⟩ := hDev
  let V := RealFrameSpace (k+2)
  have hRad (z : V) (hz : z ∈ slitSpace V) : A z z = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    exact (hT z hz z v).trans (hR z hz v)
  apply quadratic_of_actual_developedTensor_zero (by omega : 4 ≤ finrank ℝ E)
    F hF hFpos hhom hpos Z G A hZ hG hGZ hNorm hForm
  by_cases hNon : ∃ z ∈ slitSpace V, ∃ v, A z v ≠ 0
  · have hNonCopy := hNon
    obtain ⟨z₀,hz₀,_,_⟩ := hNonCopy
    obtain ⟨H,_,hH,hU,hEq5,hHom,hKer⟩ :=
      complexFrameUnitary_global (k+2) (by omega) 1 A hA hC hEx hS hRad hz₀
    have hU' (z : V) (hz : z ∈ slitSpace V) := (hU z hz).2
    have hD := complexFrame_immersionDerivative (k+2) 1 A H hS hH hEq5 hR
    let : Fact (finrank ℝ V = (k+1)+1) := ⟨finrank_euclideanSpace_fin⟩
    have h41 (z : HighRankSphere (k+2)) : finrank ℝ (A z.val).range ≠ k+1-2 :=
      frameSphere_no_rank_m_sub_two (k+2) (k+1) (by omega) 1 one_ne_zero A H hA hEx hS hC hT hRad
        hH hU' hEq5 hD hHom (hKer one_ne_zero) hNon z
    have hAnti (z : V) (hz : ‖z‖ = 1) :=
      frameAngular_no_antipodal (k+2) H A hU' hD hHom (hKer one_ne_zero) hNon (q := -z) hz
        (by simpa only [norm_neg] using hz)
    let w₀ : sphere (0 : V) 1 := ⟨radial z₀,mem_sphere_zero_iff_norm.mpr (highRank_radial_norm_eq_one hz₀)⟩
    obtain ⟨p,hp,_⟩ := frameSphereCentroid_full_rank (k+2) (k+1) 1 A H hS hH hU' hEq5 hD
      (hKer one_ne_zero) hRad hAnti w₀
    exact False.elim (highRank_actual_vandermonde_sphere_contradiction k hk 1 one_ne_zero A H
      hA hEx hS hC hT hH hU' hEq5 hD hHom (hKer one_ne_zero) hNon hRad ⟨p,hp⟩ h41)
  · intro z hz
    apply ContinuousLinearMap.ext
    intro v
    by_contra h
    exact hNon ⟨z,hz,v,by simpa only [zero_apply] using h⟩

/-- The original Laugwitz statement in every dimension n≥4. -/
theorem hessianEuclidean_quadratic_dimension_ge_four
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    (hd : 4 ≤ finrank ℝ E) (F : E → ℝ) (hF : ContDiffOn ℝ ∞ F (slitSpace E))
    (hFpos : ∀ x ≠ 0, 0 < F x)
    (hpos : ∀ x ∈ slitSpace E, ∀ v ≠ 0, 0 < hessianMetric F x v v)
    (hhom : ∀ {c : ℝ}, 0 < c → ∀ y, F (c • y) = c * F y)
    (hflat : HasFlatLeviCivitaConnectionOn (slitSpace E) (hessianMetric F)) :
    ∃ q : LinearMap.BilinForm ℝ E, (∀ u v, q u v = q v u) ∧
      (∀ v, v ≠ 0 → 0 < q v v) ∧ ∀ y, F y ^ 2 = q y y := by
  have hSlit : ∃ q : LinearMap.BilinForm ℝ E, (∀ u v, q u v = q v u) ∧
      (∀ v, v ≠ 0 → 0 < q v v) ∧ ∀ y, y ≠ 0 → F y ^ 2 = q y y := by
    by_cases h : finrank ℝ E = 4
    · exact hessianEuclidean_quadratic_dimensionFour h F hF hFpos hpos hhom hflat
    · exact hessianEuclidean_quadratic_dimension_ge_five (by omega) F hF hFpos hpos hhom hflat
  obtain ⟨q,hq,hqP,hqE⟩ := hSlit
  have h0 : F 0 = 0 := by
    have h := hhom (c := 2) (by norm_num) (0 : E)
    rw [smul_zero] at h
    linarith
  refine ⟨q,hq,hqP,?_⟩
  intro y
  by_cases h : y = 0
  · subst y
    simp [h0]
  · exact hqE y h

/-- The formal statement declared in the original project, with
the same flatness meaning and no additional hypothesis. -/
theorem laugwitzConjecture_verified : LaugwitzConjecture := by
  intro V _ _ _ hd F hPos hHom hSmooth hPosH hFlat
  obtain ⟨q,hq,hqPos,hqF⟩ := hessianEuclidean_quadratic_dimension_ge_four hd F
    hSmooth hPos hPosH hHom hFlat
  exact ⟨q,hq,hqPos,fun y _ ↦ hqF y⟩

/-- The exact punctured-domain statement of Theorem 1.1. A value
assigned at the removed origin is immaterial and is not constrained. -/
theorem hessianEuclidean_quadratic_punctured
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hd : 4 ≤ finrank ℝ E) (F : E → ℝ) (hF : ContDiffOn ℝ ∞ F (slitSpace E))
    (hFpos : ∀ x ≠ 0, 0 < F x)
    (hpos : ∀ x ∈ slitSpace E, ∀ v ≠ 0, 0 < hessianMetric F x v v)
    (hhom : ∀ {c : ℝ}, 0 < c → ∀ y ≠ 0, F (c • y) = c * F y)
    (hflat : HasFlatLeviCivitaConnectionOn (slitSpace E) (hessianMetric F)) :
    ∃ q : LinearMap.BilinForm ℝ E, (∀ u v, q u v = q v u) ∧
      (∀ v, v ≠ 0 → 0 < q v v) ∧ ∀ y ≠ 0, F y ^ 2 = q y y := by
  classical
  let D := slitSpace E
  have hD : IsOpen D := isOpen_slitSpace E
  let f (x : E) := if x = 0 then 0 else F x
  have hf (x : E) (hx : x ∈ D) : f x = F x := ite_eq_right (show x ≠ 0 from hx)
  have hfg (x : E) (hx : x ∈ D) : energy f =ᶠ[𝓝 x] energy F :=
    (show ∀ᶠ y in 𝓝 x, y ∈ D from hD.mem_nhds hx).mono
      (fun y hy ↦ by simp only [energy,hf y hy])
  have hg (x : E) (hx : x ∈ D) : hessianMetric f x = hessianMetric F x := by
    change fderiv ℝ (fderiv ℝ (energy f)) x = fderiv ℝ (fderiv ℝ (energy F)) x
    have he : fderiv ℝ (energy f) =ᶠ[𝓝 x] fderiv ℝ (energy F) :=
      (show ∀ᶠ y in 𝓝 x, y ∈ D from hD.mem_nhds hx).mono
        (fun y hy ↦ (hfg y hy).fderiv_eq)
    exact he.fderiv_eq
  obtain ⟨Γ,hΓ,hCurv⟩ := hflat
  have hfl : HasFlatLeviCivitaConnectionOn D (hessianMetric f) := by
    refine ⟨Γ,⟨hΓ.smooth,?_,hΓ.torsionFree⟩,hCurv⟩
    intro x hx u v w
    have he : (fun y ↦ hessianMetric f y v w) =ᶠ[𝓝 x]
        (fun y ↦ hessianMetric F y v w) :=
      (show ∀ᶠ y in 𝓝 x, y ∈ D from hD.mem_nhds hx).mono
        (fun y hy ↦ congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ ↦ L v w) (hg y hy))
    rw [he.fderiv_eq,hg x hx]
    exact hΓ.metricCompatible x hx u v w
  have hfhom : ∀ {c : ℝ}, 0 < c → ∀ y, f (c • y) = c * f y := by
    intro c hc y
    by_cases hy : y = 0
    · subst y
      simp [f]
    · have hn : c • y ≠ 0 := smul_ne_zero hc.ne' hy
      rw [hf _ hn,hf _ hy]
      exact hhom hc y hy
  obtain ⟨q,hq,hqPos,hqF⟩ := hessianEuclidean_quadratic_dimension_ge_four hd f
    (hF.congr hf) (fun x hx ↦ (hf x hx).symm ▸ hFpos x hx)
    (fun x hx v hv ↦ (hg x hx).symm ▸ hpos x hx v hv) hfhom hfl
  exact ⟨q,hq,hqPos,fun y hy ↦ by simpa only [hf y hy] using hqF y⟩
