import HomogeneousRanders.ActualLocalAmbientFlow

/-! Compact-local-to-global Lipschitz bound proved here, rather
than depending on a theorem added after the v4.24 baseline.
The diagonal uses local Lipschitz neighborhoods; off the diagonal
the bounded image and a positive distance lower bound suffice. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped BigOperators

theorem compactLocallyLipschitzBounded {E V : Type*} [MetricSpace E]
    [NormedAddCommGroup V] (K : Set E) (f : E → V)
    (hK : IsCompact K) (hlocal : LocallyLipschitzOn K f)
    (B : ℝ) (hB : 0≤B) (hb : ∀ z∈K, ‖f z‖≤B) :
    ∃ L : NNReal, LipschitzOnWith L f K := by
  classical
  let S := K ×ˢ K
  have hS : IsCompact S := hK.prod hK
  have hnear : ∀ z∈S, ∃ c : NNReal,
      {w : E × E | dist (f w.1) (f w.2)≤(c:ℝ)*dist w.1 w.2}∈nhdsWithin z S := by
    intro z hz
    by_cases hdiag : z.1=z.2
    · obtain ⟨c,U,hU,hLip⟩ := hlocal hz.1
      obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhdsWithin_iff.mp hU
      refine ⟨c,Metric.mem_nhdsWithin_iff.mpr ⟨ε,hε,?_⟩⟩
      intro w hw
      have hw1 : dist w.1 z.1<ε := (le_max_left _ _).trans_lt hw.1
      have hw2 : dist w.2 z.1<ε := by
        rw [hdiag]
        exact (le_max_right _ _).trans_lt hw.1
      exact hLip.dist_le_mul _ (hsub ⟨hw1,hw.2.1⟩) _ (hsub ⟨hw2,hw.2.2⟩)
    · let d := dist z.1 z.2
      have hd : 0<d := dist_pos.mpr hdiag
      let c : NNReal := ⟨4*B/d,by positivity⟩
      refine ⟨c,Metric.mem_nhdsWithin_iff.mpr ⟨d/4,by positivity,?_⟩⟩
      intro w hw
      have hw1 : dist w.1 z.1<d/4 := (le_max_left _ _).trans_lt hw.1
      have hw2 : dist w.2 z.2<d/4 := (le_max_right _ _).trans_lt hw.1
      have htri : d≤dist z.1 w.1+dist w.1 w.2+dist w.2 z.2 := by
        have h1 := dist_triangle z.1 w.1 z.2
        have h2 := dist_triangle w.1 w.2 z.2
        unfold d
        linarith
      have hdist : d/2≤dist w.1 w.2 := by
        rw [dist_comm z.1 w.1] at htri
        linarith
      have hnorm : dist (f w.1) (f w.2)≤2*B := by
        rw [dist_eq_norm]
        have h := norm_sub_le (f w.1) (f w.2)
        linarith [hb w.1 hw.2.1,hb w.2 hw.2.2]
      change dist (f w.1) (f w.2)≤(4*B/d)*dist w.1 w.2
      calc
        _≤2*B := hnorm
        _=(4*B/d)*(d/2) := by field_simp [ne_of_gt hd]; ring
        _≤_ := mul_le_mul_of_nonneg_left hdist (by positivity)
  let c : (E × E) → NNReal := fun z => if hz : z∈S then Classical.choose (hnear z hz) else 0
  let U := fun z : E × E => {w : E × E | dist (f w.1) (f w.2)≤(c z:ℝ)*dist w.1 w.2}
  have hU : ∀ z∈S, U z∈nhdsWithin z S := by
    intro z hz
    unfold U c
    rw [dif_pos hz]
    exact Classical.choose_spec (hnear z hz)
  obtain ⟨s,_,hcover⟩ := hS.elim_nhdsWithin_subcover U hU
  let L : NNReal := ∑ z∈s, c z
  refine ⟨L,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  have hp : (x,y)∈S := ⟨hx,hy⟩
  obtain ⟨z,hzs,hzw⟩ := Set.mem_iUnion₂.mp (hcover hp)
  have hcz : c z≤L := by
    unfold L
    exact Finset.single_le_sum (fun _ _ => zero_le _) hzs
  exact hzw.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcz) dist_nonneg)

end
end HomogeneousRanders
