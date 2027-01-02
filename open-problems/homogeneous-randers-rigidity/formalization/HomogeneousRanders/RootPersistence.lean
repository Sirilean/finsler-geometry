import HomogeneousRanders.CommonTimeContinuation

/-!
# Simple-root persistence without assumed root functions

A continuous derivative of nonzero value at the root provides
strictly opposite signs at nearby endpoints by the mean-value
theorem. Continuity in the direction preserves those signs, and the
intermediate value theorem gives a genuine earlier positive zero.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology

theorem localRootSignsOfPositiveDerivative (f g : ℝ → ℝ) (t T : ℝ)
    (ht : 0<t) (htT : t<T) (hz : f t=0)
    (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : ContinuousAt g t) (hpos : 0<g t) :
    ∃ a b, 0<a ∧ a<t ∧ t<b ∧ b<T ∧ f a<0 ∧ 0<f b := by
  have he : ∀ᶠ x in nhds t, 0<g x := hg.eventually (lt_mem_nhds hpos)
  obtain ⟨ε,hε,hεmem⟩ := Metric.mem_nhds_iff.mp he
  let δ := min (ε/2) (min (t/2) ((T-t)/2))
  have hδ : 0<δ := lt_min (by positivity) (lt_min (by positivity) (by linarith))
  have hδε : δ<ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδt : δ<t := by
    have := (min_le_right (ε/2) (min (t/2) ((T-t)/2))).trans (min_le_left _ _)
    linarith
  have hδT : δ<T-t := by
    have := (min_le_right (ε/2) (min (t/2) ((T-t)/2))).trans (min_le_right _ _)
    linarith
  let a := t-δ
  let b := t+δ
  have hat : a<t := by unfold a; linarith
  have htb : t<b := by unfold b; linarith
  have hc : ∀ u v, ContinuousOn f (Set.Icc u v) :=
    fun u v x _ => (hd x).continuousAt.continuousWithinAt
  have hf : ∀ u v, DifferentiableOn ℝ f (Set.Ioo u v) :=
    fun u v x _ => (hd x).differentiableAt.differentiableWithinAt
  obtain ⟨x,hx,hxe⟩ := exists_deriv_eq_slope f hat (hc a t) (hf a t)
  obtain ⟨y,hy,hye⟩ := exists_deriv_eq_slope f htb (hc t b) (hf t b)
  have hxε : x∈Metric.ball t ε := by
    change dist x t<ε
    rw [Real.dist_eq,abs_lt]
    unfold a at hx
    constructor <;> linarith [hx.1,hx.2]
  have hyε : y∈Metric.ball t ε := by
    change dist y t<ε
    rw [Real.dist_eq,abs_lt]
    unfold b at hy
    constructor <;> linarith [hy.1,hy.2]
  have hxpos := hεmem hxε
  have hypos := hεmem hyε
  rw [(hd x).deriv,hz] at hxe
  rw [(hd y).deriv,hz] at hye
  have hxgap : 0<0-f a := (div_pos_iff_of_pos_right (sub_pos.mpr hat)).mp
    (by rw [←hxe]; exact hxpos)
  have hygap : 0<f b-0 := (div_pos_iff_of_pos_right (sub_pos.mpr htb)).mp
    (by rw [←hye]; exact hypos)
  refine ⟨a,b,?_,hat,htb,?_,?_,?_⟩ <;> unfold a b at * <;> linarith

theorem localRootSignsOfNonzeroDerivative (f g : ℝ → ℝ) (t T : ℝ)
    (ht : 0<t) (htT : t<T) (hz : f t=0)
    (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : ContinuousAt g t) (hne : g t≠0) :
    ∃ a b, 0<a ∧ a<t ∧ t<b ∧ b<T ∧
      ((f a<0 ∧ 0<f b) ∨ (0<f a ∧ f b<0)) := by
  rcases lt_or_gt_of_ne hne with hneg|hpos
  · obtain ⟨a,b,ha,hat,htb,hb,hsa,hsb⟩ :=
      localRootSignsOfPositiveDerivative (fun x => -f x) (fun x => -g x) t T
        ht htT (by simp [hz]) (fun x => (hd x).neg) hg.neg (by linarith)
    exact ⟨a,b,ha,hat,htb,hb,Or.inr ⟨by linarith,by linarith⟩⟩
  · obtain ⟨a,b,ha,hat,htb,hb,hsa,hsb⟩ :=
      localRootSignsOfPositiveDerivative f g t T ht htT hz hd hg hpos
    exact ⟨a,b,ha,hat,htb,hb,Or.inl ⟨hsa,hsb⟩⟩

theorem simpleRootPersists {P : Type*} [TopologicalSpace P]
    (s d : P → ℝ → ℝ) (u : P) (t T : ℝ)
    (ht : 0<t) (htT : t<T) (hz : s u t=0)
    (hd : ∀ x, HasDerivAt (s u) (d u x) x)
    (hdt : ContinuousAt (d u) t) (hne : d u t≠0)
    (hc : ∀ x, ContinuousAt (fun v => s v x) u)
    (hct : ∀ v, Continuous (s v)) :
    ∀ᶠ v in nhds u, ∃ τ, 0<τ ∧ τ<T ∧ s v τ=0 := by
  obtain ⟨a,b,ha,hat,htb,hb,hsgn⟩ :=
    localRootSignsOfNonzeroDerivative (s u) (d u) t T ht htT hz hd hdt hne
  have hab := hat.trans htb
  rcases hsgn with ⟨hsa,hsb⟩ | ⟨hsa,hsb⟩
  · filter_upwards [(hc a).eventually (gt_mem_nhds hsa),
      (hc b).eventually (lt_mem_nhds hsb)] with v hva hvb
    have hmem : (0:ℝ)∈Set.Icc (s v a) (s v b) := ⟨hva.le,hvb.le⟩
    obtain ⟨τ,hτ,hval⟩ := intermediate_value_Icc hab.le (hct v).continuousOn hmem
    exact ⟨τ,ha.trans_le hτ.1,hτ.2.trans_lt hb,hval⟩
  · filter_upwards [(hc a).eventually (lt_mem_nhds hsa),
      (hc b).eventually (gt_mem_nhds hsb)] with v hva hvb
    have hmem : (0:ℝ)∈Set.Icc ((-s v a)) ((-s v b)) :=
      ⟨by linarith,by linarith⟩
    obtain ⟨τ,hτ,hval⟩ := intermediate_value_Icc hab.le (hct v).neg.continuousOn hmem
    exact ⟨τ,ha.trans_le hτ.1,hτ.2.trans_lt hb,by linarith⟩

end
end HomogeneousRanders
