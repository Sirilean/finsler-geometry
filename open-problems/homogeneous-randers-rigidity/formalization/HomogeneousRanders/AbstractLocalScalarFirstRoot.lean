import HomogeneousRanders.AbstractScalarFirstRootImplicit

/-! Use only actual local smoothness on the bounded joint time and
initial-coordinate region; no artificial global curvature extension
is an extra geometric assumption. The smooth cutoff is constructed
and the true original angle is identified on that window. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff

theorem abstractLocalScalarFirstRoot {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    (K : ℝ×E→ℝ) (z₀ : E) (δ R T : ℝ) (hδ : 0<δ) (hT : 0<T) (hTR : T<R)
    (hK : ∀ p∈Icc (-R) R ×ˢ Metric.closedBall z₀ δ,ContDiffAt ℝ ∞ K p)
    (θ₀ : ℝ→ℝ) (h0 : θ₀ 0=0)
    (hθ : ∀ t∈Ioo (-R) R,HasDerivAt θ₀ (scalarJacobiAngleField (fun s=>K (s,z₀)) t (θ₀ t)) t)
    (hπ : θ₀ T=Real.pi) :
    ∃ τ : E→ℝ,ContDiffAt ℝ 1 τ z₀ ∧ τ z₀=T ∧
      ∀ᶠ z in nhds z₀,∃ θ : ℝ→ℝ,θ 0=0 ∧
        (∀ t∈Ioo (-R) R,HasDerivAt θ (scalarJacobiAngleField (fun s=>K (s,z)) t (θ t)) t) ∧
        0<τ z ∧ τ z<R ∧ Real.sin (θ (τ z))=0 ∧
        ∀ t,0<t→t<τ z→Real.sin (θ t)≠0 := by
  have hR : 0<R := hT.trans hTR
  let S := (T+R)/2
  have hTS : T<S := by unfold S;linarith
  have hSR : S<R := by unfold S;linarith
  have hS := hT.trans hTS
  have hδ' := half_pos hδ
  let C := Icc (-S) S ×ˢ Metric.closedBall z₀ (δ/2)
  have hC : IsCompact C := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨K',hK',_,hEq⟩ := smoothCompactExtensionOfOpenLocal C hC K (by
    intro p hp
    refine ⟨K,?_⟩
    have ho : p∈Ioo (-R) R ×ˢ Metric.ball z₀ δ :=
      ⟨⟨lt_of_lt_of_le (neg_lt_neg hSR) hp.1.1,hp.1.2.trans_lt hSR⟩,
        Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hp.2).trans_lt (half_lt_self hδ))⟩
    filter_upwards [(isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds ho] with w hw
    exact ⟨hK w ⟨⟨hw.1.1.le,hw.1.2.le⟩,Metric.ball_subset_closedBall hw.2⟩,fun _=>rfl⟩)
  have hz₀ : z₀∈Metric.closedBall z₀ (δ/2) := Metric.mem_closedBall_self hδ'.le
  let κ := fun t=>K' (t,z₀)
  have hκ : Continuous κ := hK'.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨φ,hφ0,hφ⟩ := scalarJacobiAngleGlobal κ hκ 0
  obtain ⟨r,hr,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0,⟨by linarith,hS.le⟩⟩ : (Icc (-S) S).Nonempty) hκ.abs.continuousOn
  let B : NNReal := ⟨|κ r|,abs_nonneg _⟩
  have hB : ∀ t∈Icc (-S) S,|κ t|≤(B:ℝ) := fun t ht=>hmax ht
  have hreg : ∀ t∈Ioo (-S) S,κ t=K (t,z₀) := by
    intro t ht
    exact (hEq (show (t,z₀)∈C from ⟨⟨ht.1.le,ht.2.le⟩,hz₀⟩)).symm
  have hθ' : ∀ t∈Ioo (-S) S,HasDerivAt θ₀ (scalarJacobiAngleField κ t (θ₀ t)) t := by
    intro t ht
    unfold scalarJacobiAngleField
    rw [hreg t ht]
    exact hθ t ⟨(neg_lt_neg hSR).trans ht.1,ht.2.trans hSR⟩
  have huniq := ODE_solution_unique_of_mem_Ioo (v:=scalarJacobiAngleField κ) (s:=fun _=>(univ:Set ℝ))
    (fun t ht=>(scalarJacobiAngleFieldLipschitz κ t B (hB t ⟨ht.1.le,ht.2.le⟩)).lipschitzOnWith)
    (show (0:ℝ)∈Ioo (-S) S from ⟨by linarith,hS⟩)
    (fun t ht=>⟨hφ t,mem_univ _⟩) (fun t ht=>⟨hθ' t ht,mem_univ _⟩) (hφ0.trans h0.symm)
  have hφπ : φ T=Real.pi := (huniq ⟨by linarith,hTS⟩).trans hπ
  obtain ⟨τ,hτ,hτ0,hFam⟩ := abstractScalarFirstAngleRootLocal K' hK' z₀ T hT φ hφ0 hφ hφπ
  refine ⟨τ,hτ,hτ0,?_⟩
  have hτR : ∀ᶠ z in nhds z₀,τ z<S :=
    hτ.continuousAt.eventually (by rw [hτ0];exact Iio_mem_nhds hTS)
  filter_upwards [hFam,hτR,Metric.closedBall_mem_nhds z₀ hδ'] with z hz hτz hzB
  obtain ⟨θ,hθ0,hθD,hτpos,hτzero,hNo⟩ := hz
  let clamp := fun t : ℝ => max (-R) (min t R)
  let L := fun t => K (clamp t,z)
  have hL : Continuous L := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hmem : (clamp t,z)∈Icc (-R) R ×ˢ Metric.closedBall z₀ δ :=
      ⟨⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩,
        Metric.closedBall_subset_closedBall (half_lt_self hδ).le hzB⟩
    have hmap : ContinuousAt (fun r=>(clamp r,z)) t := by unfold clamp;fun_prop
    exact (hK _ hmem).continuousAt.comp (f:=fun r=> (clamp r,z)) hmap
  obtain ⟨ψ,hψ0,hψ⟩ := scalarJacobiAngleGlobal L hL 0
  have hc : ∀ t∈Ioo (-R) R,L t=K (t,z) := by
    intro t ht
    unfold L clamp
    rw [min_eq_left ht.2.le,max_eq_right ht.1.le]
  have hd : ∀ t∈Ioo (-S) S,HasDerivAt θ (scalarJacobiAngleField L t (θ t)) t := by
    intro t ht
    have he := hEq (show (t,z)∈C from ⟨⟨ht.1.le,ht.2.le⟩,hzB⟩)
    have eq := hc t ⟨(neg_lt_neg hSR).trans ht.1,ht.2.trans hSR⟩
    have h := hθD t
    unfold scalarJacobiAngleField at h ⊢
    rwa [eq,he]
  obtain ⟨b,_,hb⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0,⟨by linarith,hS.le⟩⟩ : (Icc (-S) S).Nonempty) hL.abs.continuousOn
  let M : NNReal := ⟨|L b|,abs_nonneg _⟩
  have he : ∀ t∈Ioo (-S) S,ψ t=θ t := by
    intro t ht
    exact ODE_solution_unique_of_mem_Ioo (v:=scalarJacobiAngleField L) (s:=fun _=>(univ:Set ℝ))
      (fun r hr=>(scalarJacobiAngleFieldLipschitz L r M (hb ⟨hr.1.le,hr.2.le⟩)).lipschitzOnWith)
      (show (0:ℝ)∈Ioo (-S) S from ⟨by linarith,hS⟩)
      (fun r _=>⟨hψ r,mem_univ _⟩) (fun r hr=>⟨hd r hr,mem_univ _⟩) (hψ0.trans hθ0.symm) ht
  refine ⟨ψ,hψ0,?_,hτpos,hτz.trans hSR,?_,?_⟩
  · intro t ht
    have h := hψ t
    unfold scalarJacobiAngleField at h ⊢
    rwa [hc t ht] at h
  · rwa [he _ ⟨by linarith,hτz⟩]
  · intro t ht hl
    rw [he t ⟨by linarith,hl.trans hτz⟩]
    exact hNo t ht hl

end
end HomogeneousRanders
