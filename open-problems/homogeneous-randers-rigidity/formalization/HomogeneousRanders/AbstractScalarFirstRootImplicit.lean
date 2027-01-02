import HomogeneousRanders.AbstractScalarAngleParametricWindow
import HomogeneousRanders.ActualFirstTimeImplicit

/-! Generic real first-zero characterization and genuine implicit
first-root continuity in finite-dimensional coordinate parameters.
The geometric interpretation is determined separately by the actual
normal Jacobi equation, not by an assumed root-selection function. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff

theorem scalarAngleFirstSineZeroIffPi (κ θ : ℝ→ℝ)
    (hκ : Continuous κ) (hθ0 : θ 0=0)
    (hθ : ∀ t,HasDerivAt θ (scalarJacobiAngleField κ t (θ t)) t) (T : ℝ) :
    (0<T ∧ Real.sin (θ T)=0 ∧ ∀ t,0<t→t<T→Real.sin (θ t)≠0) ↔
      0<T ∧ θ T=Real.pi := by
  have hc : Continuous θ := continuous_iff_continuousAt.mpr (fun t=>(hθ t).continuousAt)
  have hpos := scalarAnglePositiveAtPositiveTime κ θ hκ hθ0 hθ
  have hgt : ∀ t,0<t→Real.sin (θ t)=0→Real.pi≤θ t := by
    intro t ht hz
    by_contra h
    exact (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (hpos t ht) (lt_of_not_ge h))) hz
  have hcross : ∀ t,0<t→Real.pi≤θ t→∃ r,0<r ∧ r≤t ∧ θ r=Real.pi := by
    intro t ht h
    obtain ⟨r,hr,he⟩ := intermediate_value_Icc ht.le hc.continuousOn
      (show Real.pi∈Icc (θ 0) (θ t) from ⟨by rw [hθ0];exact Real.pi_pos.le,h⟩)
    have hr0 : 0<r := lt_of_le_of_ne hr.1 (by intro h;rw [←h,hθ0] at he;exact Real.pi_ne_zero he.symm)
    exact ⟨r,hr0,hr.2,he⟩
  constructor
  · rintro ⟨hT,hz,hNZ⟩
    obtain ⟨r,hr,hrT,he⟩ := hcross T hT (hgt T hT hz)
    have hrEq : r=T := eq_of_le_of_not_lt hrT
      (fun hlt=>hNZ r hr hlt (by rw [he,Real.sin_pi]))
    exact ⟨hT,hrEq ▸ he⟩
  · rintro ⟨hT,hπ⟩
    refine ⟨hT,by rw [hπ,Real.sin_pi],?_⟩
    intro t ht htT hz
    obtain ⟨r,hr,hrt,he⟩ := hcross t ht (hgt t ht hz)
    have heq := scalarAnglePiUnique κ θ hκ hθ r T hr hT he hπ
    exact (not_lt_of_ge (heq ▸ hrt)) htT

theorem abstractScalarFirstAngleRootLocal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    (K : ℝ×E→ℝ) (hK : ContDiff ℝ ∞ K) (z₀ : E) (T : ℝ) (hT : 0<T)
    (θ₀ : ℝ→ℝ) (hθ₀ : θ₀ 0=0)
    (hθ : ∀ t,HasDerivAt θ₀ (scalarJacobiAngleField (fun s=>K (s,z₀)) t (θ₀ t)) t)
    (hπ : θ₀ T=Real.pi) :
    ∃ τ : E→ℝ,ContDiffAt ℝ 1 τ z₀ ∧ τ z₀=T ∧
      ∀ᶠ z in nhds z₀,∃ θ : ℝ→ℝ,θ 0=0 ∧
        (∀ t,HasDerivAt θ (scalarJacobiAngleField (fun s=>K (s,z)) t (θ t)) t) ∧
        0<τ z ∧ Real.sin (θ (τ z))=0 ∧
        ∀ t,0<t→t<τ z→Real.sin (θ t)≠0 := by
  let R := T+1
  have hR : 0<R := by dsimp [R];linarith
  obtain ⟨Θ,hΘ,hFam⟩ := abstractScalarAngleParametricWindow K hK z₀ 1 R (by norm_num) hR
  obtain ⟨θ,hθ0,hθD,hEq⟩ := hFam z₀ (by simp)
  -- The two actual globally solved phase functions have the same
  -- initial value. Uniqueness of their globally Lipschitz-in-angle
  -- scalar ODE identifies every finite-window value.
  have hκ : Continuous (fun s=>K (s,z₀)) := hK.continuous.comp (continuous_id.prodMk continuous_const)
  have hθθ : ∀ t,θ t=θ₀ t := by
    intro t
    let S := |t|+1
    have hS : 0<S := by dsimp [S];positivity
    obtain ⟨r,hr,hmax⟩ := isCompact_Icc.exists_isMaxOn
      (⟨0,⟨by linarith,hS.le⟩⟩ : (Icc (-S) S).Nonempty) hκ.abs.continuousOn
    let B : NNReal := ⟨|K (r,z₀)|,abs_nonneg _⟩
    have hB : ∀ s∈Icc (-S) S,|K (s,z₀)|≤(B:ℝ) := fun s hs=>hmax hs
    have ht : t∈Ioo (-S) S := ⟨by dsimp [S];linarith [neg_abs_le t],by dsimp [S];linarith [le_abs_self t]⟩
    exact ODE_solution_unique_of_mem_Ioo (v:=scalarJacobiAngleField (fun s=>K (s,z₀)))
      (s:=fun _=>(univ:Set ℝ))
      (fun s hs=>(scalarJacobiAngleFieldLipschitz (fun r=>K (r,z₀)) s B (hB s ⟨hs.1.le,hs.2.le⟩)).lipschitzOnWith)
      (show (0:ℝ)∈Ioo (-S) S from ⟨by linarith,hS⟩)
      (fun s hs=>⟨hθD s,mem_univ _⟩) (fun s hs=>⟨hθ s,mem_univ _⟩)
      (hθ0.trans hθ₀.symm) ht
  have hTR : T∈Ioo (-R) R := ⟨by dsimp [R];linarith,by dsimp [R];linarith⟩
  have hΘT : Θ (T,z₀)=Real.pi := (hEq T hTR).trans ((hθθ T).trans hπ)
  have hnear : (fun t=>Θ (t,z₀)) =ᶠ[nhds T] θ₀ := by
    filter_upwards [isOpen_Ioo.mem_nhds hTR] with t ht
    exact (hEq t ht).trans (hθθ t)
  have hder : HasDerivAt (fun t=>Θ (t,z₀)) 1 T := by
    have he := hθ T
    rw [scalarJacobiAngleField,hπ,Real.cos_pi,Real.sin_pi] at he
    norm_num at he
    exact he.congr_of_eventuallyEq hnear
  obtain ⟨τ,hτ,hτ0,hτroot⟩ := implicitScalarTimeAtUnitSpeed Θ hΘ T z₀ hder
  refine ⟨τ,hτ,hτ0,?_⟩
  have hτpos : ∀ᶠ z in nhds z₀,τ z∈Ioo 0 R :=
    hτ.continuousAt.eventually (by rw [hτ0];exact isOpen_Ioo.mem_nhds ⟨hT,hTR.2⟩)
  filter_upwards [hτroot,hτpos,Metric.closedBall_mem_nhds z₀ (by norm_num : (0:ℝ)<1)] with z hzRoot hzT hz
  obtain ⟨φ,hφ0,hφ,hreg⟩ := hFam z hz
  have hφπ : φ (τ z)=Real.pi := by rw [←hreg (τ z) ⟨by linarith [hzT.1,hR],hzT.2⟩,hzRoot,hΘT]
  have hkz : Continuous (fun s=>K (s,z)) := hK.continuous.comp (continuous_id.prodMk continuous_const)
  exact ⟨φ,hφ0,hφ,(scalarAngleFirstSineZeroIffPi _ φ hkz hφ0 hφ (τ z)).mpr ⟨hzT.1,hφπ⟩⟩

end
end HomogeneousRanders
