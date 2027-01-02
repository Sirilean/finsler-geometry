import HomogeneousRanders.ActualSmoothCompactExtension
import HomogeneousRanders.ODEFlowC1Dependence

/-! A single smooth bounded ambient vector field yields the entire
actual unit-geodesic family. The actual compact tangent locus
is invariant by uniqueness against its previously constructed
true curves. Smooth dependence is obtained from the independently
proved actual C1 ODE family theorem on compact convex balls. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff Interval
open Filter Topology Set

theorem compactSupportBounded {E G : Type*} [TopologicalSpace E] [T2Space E]
    [NormedAddCommGroup G] (A : E→G) (hA : Continuous A) (hK : HasCompactSupport A) :
    ∃ B : NNReal, ∀ x, ‖A x‖≤(B:ℝ) := by
  let K := tsupport A
  have hC : IsCompact K := hK
  have hBound := (hC.image_of_continuousOn (continuous_norm.comp_continuousOn hA.continuousOn)).bddAbove
  obtain ⟨C,hC'⟩ := hBound
  let B : NNReal := ⟨max C 0,le_max_right _ _⟩
  refine ⟨B,?_⟩
  intro x
  by_cases hx : x∈K
  · exact (hC' ⟨x,hx,rfl⟩).trans (le_max_left _ _)
  · have h0 : A x=0 := by
      by_contra h; exact hx (subset_closure (show x ∈ Function.support A from h))
    rw [h0,norm_zero]
    exact B.2

theorem globalLipschitzODEUnique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E→E) (L : NNReal) (hL : LipschitzWith L A) (u v : ℝ→E)
    (hu : ∀ t, HasDerivAt u (A (u t)) t) (hv : ∀ t, HasDerivAt v (A (v t)) t)
    (h0 : u 0=v 0) : ∀ t, u t=v t := by
  intro t
  let R := |t|+1
  have hR : 0<R := by unfold R;positivity
  exact ODE_solution_unique_of_mem_Ioo (v:=fun (_:ℝ) => A)
    (s:=fun _ => (Set.univ:Set E)) (fun _ _ => hL.lipschitzOnWith)
    (show (0:ℝ)∈Ioo (-R) R from ⟨by linarith,hR⟩)
    (fun r _ => ⟨hu r,mem_univ _⟩) (fun r _ => ⟨hv r,mem_univ _⟩) h0
    (show t∈Ioo (-R) R from ⟨by unfold R;linarith [neg_abs_le t],by unfold R;linarith [le_abs_self t]⟩)

theorem boundedActualOrbitDisplacement {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E→E) (u : ℝ→E)
    (hA : Continuous A) (B : ℝ) (hB : ∀ x, ‖A x‖≤B)
    (hu : ∀ t, HasDerivAt u (A (u t)) t) (t : ℝ) (ht : 0≤t) :
    ‖u t-u 0‖≤B*t := by
  have hc : Continuous u := continuous_iff_continuousAt.mpr (fun s => (hu s).continuousAt)
  have hfc : Continuous (fun s => A (u s)) := hA.comp hc
  have hf : (∫ s in (0:ℝ)..t, A (u s))=u t-u 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hu s) (hfc.intervalIntegrable _ _)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun s => A (u s)) (a:=0) (b:=t) (C:=B) (fun s hs => hB _)
  rwa [hf,sub_zero,abs_of_nonneg ht] at hi

theorem smoothCompactActualFlowC1
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    (A : E→E) (hA : ContDiff ℝ ∞ A) (hK : HasCompactSupport A) :
    ∃ flow : E→ℝ→E,
      (∀ x, flow x 0=x) ∧
      (∀ x t, HasDerivAt (flow x) (A (flow x t)) t) ∧
      ∀ T, 0≤T → ∃ J : E→ℝ→E→L[ℝ] E,
        (∀ x, J x 0=ContinuousLinearMap.id ℝ E) ∧
        (∀ x t, t∈Icc 0 T → HasDerivAt (J x) ((fderiv ℝ A (flow x t)).comp (J x t)) t) ∧
        (∀ x, HasFDerivAt (fun y => flow y T) (J x T) x) ∧
        ContDiff ℝ 1 (fun x => flow x T) := by
  obtain ⟨L,hL⟩ := hA.lipschitzWith_of_hasCompactSupport hK (by simp)
  obtain ⟨B,hB⟩ := compactSupportBounded A hA.continuous hK
  have hex : ∀ x, ∃ u : ℝ→E, u 0=x ∧ ∀ t, HasDerivAt u (A (u t)) t :=
    fun x => boundedLipschitzGlobalODE A L B hL hB x
  choose flow h0 hD using hex
  refine ⟨flow,h0,hD,?_⟩
  intro T hT
  have hlocal : ∀ x : E, ∃ J : E→ℝ→E→L[ℝ] E,
    (∀ y∈Metric.ball x 1, J y 0=ContinuousLinearMap.id ℝ E) ∧
    (∀ y∈Metric.ball x 1,∀ t∈Icc 0 T,
      HasDerivAt (J y) ((fderiv ℝ A (flow y t)).comp (J y t)) t) ∧
    (∀ y∈Metric.ball x 1, HasFDerivAt (fun z => flow z T) (J y T) y) ∧
    ContDiffOn ℝ 1 (fun y => flow y T) (Metric.ball x 1) := by
    intro x
    let S := Metric.closedBall x (1+(B:ℝ)*T)
    have hS : IsCompact S := isCompact_closedBall _ _
    have hC : Convex ℝ S := convex_closedBall _ _
    have hmem : ∀ y∈Metric.ball x 1, ∀ t∈Icc 0 T, flow y t∈S := by
      intro y hy t ht
      have h := boundedActualOrbitDisplacement A (flow y) hA.continuous B hB (hD y) t ht.1
      rw [h0] at h
      have hh : dist (flow y t) y≤(B:ℝ)*t := by simpa [dist_eq_norm] using h
      apply Metric.mem_closedBall.mpr
      exact (dist_triangle _ y _).trans (by
        have hY := Metric.mem_ball.mp hy
        exact (add_le_add (hh.trans (mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ (B:ℝ) from B.2))) hY.le).trans_eq (add_comm _ _))
    exact actualODEFlowC1 A S hS hC (fun x hx => hA.differentiable (by simp) x)
      (hA.continuous_fderiv (by simp)).continuousOn flow (Metric.ball x 1) Metric.isOpen_ball
      T hT (fun y hy => h0 y) (fun y hy t ht => hD y t) hmem
  choose J hJ0 hJ hJD hJC using hlocal
  let V := fun x => J x x
  have hx : ∀ x : E, x∈Metric.ball x 1 := fun x => Metric.mem_ball_self zero_lt_one
  refine ⟨V,fun x => hJ0 x x (hx x),fun x t ht => hJ x x (hx x) t ht,
    fun x => hJD x x (hx x),?_⟩
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (hJC x).contDiffAt (Metric.isOpen_ball.mem_nhds (hx x))

theorem actualUnitFamilyPreserved {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n)
    (A : (Vec ι×Vec ι)→Vec ι×Vec ι) (hA : ContDiff ℝ ∞ A) (hK : HasCompactSupport A)
    (hEq : EqOn (intrinsicAmbientField F hAtlas) A (finslerUnitTangentLocus F))
    (flow : (Vec ι×Vec ι)→ℝ→Vec ι×Vec ι)
    (h0 : ∀ z, flow z 0=z)
    (hD : ∀ z t, HasDerivAt (flow z) (A (flow z t)) t)
    (z : Vec ι×Vec ι) (hz : z∈finslerUnitTangentLocus F) :
    ∀ t, flow z t∈finslerUnitTangentLocus F := by
  obtain ⟨L,hL⟩ := hA.lipschitzWith_of_hasCompactSupport hK (by simp)
  obtain ⟨B,M,hM,hB,u,hu0,huC,hu⟩ := actualGlobalAmbientUnitFlow F hAtlas z hz
  have huD : ∀ t, HasDerivAt u (A (u t)) t := by
    intro t
    rw [←hEq (hu t).1,hB (hu t).1]
    exact (hu t).2
  have he := globalLipschitzODEUnique A L hL (flow z) u (hD z) huD
    ((h0 z).trans hu0.symm)
  intro t
  rw [he t]
  exact (hu t).1

theorem actualSmoothUnitFlowFamily {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n) :
    ∃ (A : (Vec ι×Vec ι)→Vec ι×Vec ι) (flow : (Vec ι×Vec ι)→ℝ→Vec ι×Vec ι),
      ContDiff ℝ ∞ A ∧ HasCompactSupport A ∧ EqOn (intrinsicAmbientField F hAtlas) A (finslerUnitTangentLocus F) ∧
      (∀ z, flow z 0=z) ∧ (∀ z t, HasDerivAt (flow z) (A (flow z t)) t) ∧
      (∀ z∈finslerUnitTangentLocus F,∀ t,flow z t∈finslerUnitTangentLocus F) ∧
      ∀ T, 0≤T → ∃ J : (Vec ι×Vec ι)→ℝ→(Vec ι×Vec ι)→L[ℝ](Vec ι×Vec ι),
        (∀ z,J z 0=ContinuousLinearMap.id ℝ _) ∧
        (∀ z t,t∈Icc 0 T → HasDerivAt (J z) ((fderiv ℝ A (flow z t)).comp (J z t)) t) ∧
        (∀ z,HasFDerivAt (fun y=>flow y T) (J z T) z) ∧ ContDiff ℝ 1 (fun z=>flow z T) := by
  obtain ⟨A,hA,hK,hEq⟩ := actualSmoothAmbientUnitFieldExtension F hAtlas
  obtain ⟨flow,h0,hD,hdep⟩ := smoothCompactActualFlowC1 A hA hK
  exact ⟨A,flow,hA,hK,hEq,h0,hD,actualUnitFamilyPreserved F hAtlas A hA hK hEq flow h0 hD,hdep⟩

end
end HomogeneousRanders
