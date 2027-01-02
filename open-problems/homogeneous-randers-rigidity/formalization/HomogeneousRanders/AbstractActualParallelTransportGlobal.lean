import HomogeneousRanders.AbstractActualParallelTransportLocal
import HomogeneousRanders.SphereCoveringNoReturn

/-! Extend genuine local parallel fields along any finite geodesic
interval by an actual Lebesgue-number finite bisection. Values at the
common endpoint are the same tangent vector, and the within derivatives
on the two closed intervals glue to the actual derivative on the union.
This needs neither a global ambient embedding nor a pre-existing frame. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
  (z : AbstractManifoldUnitState A)
local notation "x" => (fun r=>abstractUnitStateBase A (G.flow r z))

-- Preserve frozen section hypotheses for this declaration.
set_option linter.unusedSectionVars false in
theorem abstractActualParallelGlue
    (a b c : ℝ) (hab : a≤b) (hbc : b≤c)
    (J K : ℝ→AbstractManifoldTangent A)
    (hJ : AbstractActualParallelFieldOn A G z J (Icc a b))
    (hK : AbstractActualParallelFieldOn A G z K (Icc b c))
    (hJK : J b=K b) :
    let F := fun t=>if t≤b then J t else K t
    F a=J a ∧ F c=K c ∧ AbstractActualParallelFieldOn A G z F (Icc a c) := by
  let F := fun t=>if t≤b then J t else K t
  have hLeft : ∀ t∈Icc a b,F t=J t := fun t ht=>if_pos ht.2
  have hRight : ∀ t∈Icc b c,F t=K t := by
    intro t ht
    by_cases h : t≤b
    · rw [show t=b from h.antisymm ht.1]
      simp [F,hJK]
    · exact if_neg h
  refine ⟨hLeft a ⟨le_rfl,hab⟩,hRight c ⟨hbc,le_rfl⟩,?_⟩
  have hBase : ∀ t,abstractTangentBase A (F t)=x t := by
    intro t
    unfold F
    split_ifs
    · exact hJ.1 t
    · exact hK.1 t
  refine ⟨hBase,?_⟩
  intro t ht i hi
  let V := fun r=>abstractTangentCoordinateVelocity A i (F r)
  let aF := abstractActualParallelCoefficient A G z i t (V t)
  have hL : HasDerivWithinAt V aF (Icc a b) t := by
    by_cases h : t∈Icc a b
    · have hd := hJ.2 t h i hi
      rw [show aF=abstractActualParallelCoefficient A G z i t (abstractTangentCoordinateVelocity A i (J t)) by
        unfold aF V;rw [hLeft t h]]
      exact hd.congr (fun r hr=>by unfold V;rw [hLeft r hr]) (by unfold V;rw [hLeft t h])
    · rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
      exact HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Icc.closure_eq] : t ∉ closure (Icc a b))
  have hR : HasDerivWithinAt V aF (Icc b c) t := by
    by_cases h : t∈Icc b c
    · have hd := hK.2 t h i hi
      rw [show aF=abstractActualParallelCoefficient A G z i t (abstractTangentCoordinateVelocity A i (K t)) by
        unfold aF V;rw [hRight t h]]
      exact hd.congr (fun r hr=>by unfold V;rw [hRight r hr]) (by unfold V;rw [hRight t h])
    · rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
      exact HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Icc.closure_eq] : t ∉ closure (Icc b c))
  have hU : Icc a b∪Icc b c=Icc a c := by
    ext r
    simp only [mem_union,mem_Icc]
    constructor
    · rintro (h|h) <;> constructor <;> linarith
    · intro h
      by_cases hr : r≤b
      · exact Or.inl ⟨h.1,hr⟩
      · exact Or.inr ⟨le_of_not_ge hr,h.2⟩
  rw [←hU]
  exact hL.union hR

theorem abstractActualParallelFiniteInterval (a b : ℝ) (hab : a≤b)
    (w₀ : AbstractManifoldTangent A) (hw₀ : abstractTangentBase A w₀=x a) :
    ∃ J : ℝ→AbstractManifoldTangent A,J a=w₀ ∧ AbstractActualParallelFieldOn A G z J (Icc a b) := by
  let C := fun i : I=>x ⁻¹' (A.chart i).source
  have hx : Continuous x := (abstractUnitStateBaseContinuous A).comp (abstractAtlasCompleteFlowContinuous A G z)
  have hOpen : ∀ i,IsOpen (C i) := fun i=>(A.chart i).open_source.preimage hx
  have hC : Icc a b⊆⋃ i,C i := by
    intro t _
    obtain ⟨i,hi⟩ := A.cover (x t)
    exact mem_iUnion.2 ⟨i,hi⟩
  obtain ⟨δ,hδ,hLeb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hOpen hC
  have hsmall (l r : ℝ) (hl : l∈Icc a b) (hR : l≤r) (hlen : r-l<δ)
      (w : AbstractManifoldTangent A) (hw : abstractTangentBase A w=x l) :
      ∃ J : ℝ→AbstractManifoldTangent A,J l=w ∧ AbstractActualParallelFieldOn A G z J (Icc l r) := by
    obtain ⟨i,hi⟩ := hLeb l hl
    have hChart : ∀ t∈Icc l r,x t∈(A.chart i).source := by
      intro t ht
      apply hi
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2]
    exact abstractActualParallelLocal A G z i l r hR hChart w hw
  have hind : ∀ k : ℕ, ∀ l r : ℝ, (l ∈ Icc a b) → (r ∈ Icc a b) → l ≤ r → r-l < δ*((k:ℝ)+1) →
      ∀ w : AbstractManifoldTangent A, abstractTangentBase A w = x l →
      ∃ J : ℝ→AbstractManifoldTangent A,J l=w ∧ AbstractActualParallelFieldOn A G z J (Icc l r) := by
    intro k
    induction k with
    | zero =>
      intro l r hl hr hlr hlen w hw
      exact hsmall l r hl hlr (by simpa using hlen) w hw
    | succ k ih =>
      intro l r hl hr hlr hlen w hw
      let m := (l+r)/2
      have hk : 0 ≤ (k : ℝ) := by positivity
      have hlm : l≤m := by dsimp [m];linarith
      have hmr : m≤r := by dsimp [m];linarith
      have hm : m∈Icc a b := ⟨hl.1.trans hlm,hmr.trans hr.2⟩
      have hkδ : 0≤δ*(k:ℝ) := mul_nonneg hδ.le hk
      have h₁ : m-l<δ*((k:ℝ)+1) := by push_cast at hlen;dsimp [m];nlinarith
      have h₂ : r-m<δ*((k:ℝ)+1) := by push_cast at hlen;dsimp [m];nlinarith
      obtain ⟨J,hJ0,hJ⟩ := ih l m hl hm hlm h₁ w hw
      obtain ⟨K,hK0,hK⟩ := ih m r hm hr hmr h₂ (J m) (hJ.1 m)
      obtain ⟨hF0,_,hF⟩ := abstractActualParallelGlue A G z l m r hlm hmr J K hJ hK hK0.symm
      exact ⟨_,hF0.trans hJ0,hF⟩
  obtain ⟨k,hk⟩ := exists_nat_gt ((b-a)/δ)
  have hlen : b-a<δ*((k:ℝ)+1) := by
    have hh : b-a<(k:ℝ)*δ := (div_lt_iff₀ hδ).mp hk
    nlinarith
  exact hind k a b ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab hlen w₀ hw₀

-- Retain the frozen Hausdorff hypothesis, although taking an interior derivative does not use it.
set_option linter.unusedSectionVars false in
theorem abstractActualParallelTimeDerivative
    (a b : ℝ) (J : ℝ→AbstractManifoldTangent A)
    (hJ : AbstractActualParallelFieldOn A G z J (Icc a b))
    (t : ℝ) (ht : t∈Ioo a b) (i : I) (hi : x t∈(A.chart i).source) :
    HasDerivAt (fun r=>abstractTangentCoordinateVelocity A i (J r))
      (abstractActualParallelCoefficient A G z i t (abstractTangentCoordinateVelocity A i (J t))) t :=
  (hJ.2 t ⟨ht.1.le,ht.2.le⟩ i hi).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

end
end HomogeneousRanders
