import HomogeneousRanders.AbstractCompleteFlagCoverSphere

/-! Homogeneous completeness: compactness of a single unit state
fibre gives one common positive local existence time, which the
actual symmetry transport takes to every state. The local solution
predicate is the concrete autonomous ODE in a manifold's charts;
restriction, translation, and uniqueness are its standard local
properties, not a completeness premise. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Topology

variable {S : Type*} [TopologicalSpace S]

theorem abstractFinitePositiveLower {ι : Type*} (s : Finset ι) (r : ι→ℝ)
    (hr : ∀ i∈s,0<r i) : ∃ δ:ℝ,0<δ ∧ ∀ i∈s,δ≤r i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨δ,hδ,hlo⟩ := ih (fun j hj=>hr j (Finset.mem_insert_of_mem hj))
    refine ⟨min δ (r i),lt_min hδ (hr i (Finset.mem_insert_self _ _)),?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hlo j hj)

theorem abstractCompactFibreCommonLocalTime
    (K : Set S) (hK : IsCompact K) (Geo : ℝ→(ℝ→S)→Prop)
    (hRestrict : ∀ d e c, 0<e → e≤d → Geo d c → Geo e c)
    (hLocal : ∀ x∈K,∃ U : Set S,IsOpen U ∧ x∈U ∧
      ∃ d : ℝ,0<d ∧ ∀ y∈U,∃ c : ℝ→S,c 0=y ∧ Geo d c) :
    ∃ δ : ℝ,0<δ ∧ ∀ x∈K,∃ c : ℝ→S,c 0=x ∧ Geo δ c := by
  classical
  have hl : ∀ x : K,∃ U : Set S,IsOpen U ∧ x.val∈U ∧
      ∃ d : ℝ,0<d ∧ ∀ y∈U,∃ c : ℝ→S,c 0=y ∧ Geo d c :=
    fun x=>hLocal x.val x.property
  choose U hU hxU hD using hl
  choose d hd hsol using hD
  have hcover : K⊆⋃ x : K,U x := fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,hxU _⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U hU hcover
  obtain ⟨δ,hδ,hlo⟩ := abstractFinitePositiveLower s d (fun i _=>hd i)
  refine ⟨δ,hδ,?_⟩
  intro x hx
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hs hx)
  obtain ⟨c,hc0,hc⟩ := hsol i x hxi
  exact ⟨c,hc0,hRestrict (d i) δ c hδ (hlo i hi) hc⟩

/-- Only actual geodesic transport by the homogeneous isometries is
used. The source compact set can be a single unit tangent fibre. -/
theorem abstractHomogeneousUniformLocalTime
    (K : Set S) (hK : IsCompact K) (Geo : ℝ→(ℝ→S)→Prop)
    (hRestrict : ∀ d e c, 0<e → e≤d → Geo d c → Geo e c)
    (hLocal : ∀ x∈K,∃ U : Set S,IsOpen U ∧ x∈U ∧
      ∃ d : ℝ,0<d ∧ ∀ y∈U,∃ c : ℝ→S,c 0=y ∧ Geo d c)
    (hTransport : ∀ y : S,∃ x∈K,∃ A : S≃S,A x=y ∧
      ∀ d c,Geo d c→Geo d (A ∘ c)) :
    ∃ δ : ℝ,0<δ ∧ ∀ y : S,∃ c : ℝ→S,c 0=y ∧ Geo δ c := by
  obtain ⟨δ,hδ,hδK⟩ := abstractCompactFibreCommonLocalTime K hK Geo hRestrict hLocal
  refine ⟨δ,hδ,?_⟩
  intro y
  obtain ⟨x,hx,A,hAx,hA⟩ := hTransport y
  obtain ⟨c,hc0,hc⟩ := hδK x hx
  exact ⟨A ∘ c,by change A (c 0)=y;rw [hc0,hAx],hA δ c hc⟩

structure ActualUniformLocalFlow (S : Type*) where
  ε : ℝ
  positive : 0<ε
  flow : ℝ→S→S
  zero : ∀ z,flow 0 z=z
  additive : ∀ s t z,|s|<ε→|t|<ε→|s+t|<ε→
    flow (s+t) z=flow s (flow t z)

omit [TopologicalSpace S] in
/-- Autonomous uniqueness on the local time interval turns the
uniform true local solutions into a genuine short-time group law. -/
theorem abstractActualUniformLocalFlow [TopologicalSpace S]
    (Geo : ℝ→(ℝ→S)→Prop)
    (δ : ℝ) (hδ : 0<δ)
    (hExists : ∀ z : S,∃ c : ℝ→S,c 0=z ∧ Geo δ c)
    (hTranslate : ∀ d r s c, 0<r→|s|+r≤d→Geo d c→Geo r (fun t=>c (s+t)))
    (hUnique : ∀ d c e,0<d→Geo d c→Geo d e→c 0=e 0→
      EqOn c e (Ioo (-d) d)) :
    ∃ P : ActualUniformLocalFlow S, P.ε=δ/3 ∧
      ∀ z,Geo δ (fun t=>P.flow t z) := by
  classical
  choose c hc0 hc using hExists
  let e := δ/3
  have he : 0<e := by dsimp [e];positivity
  have hle : e≤δ := by dsimp [e];linarith
  let φ : ℝ→S→S := fun t z=>c z t
  have hAdd : ∀ s t z,|s|<e→|t|<e→|s+t|<e→φ (s+t) z=φ s (φ t z) := by
    intro s t z hs ht hst
    have h1 : |t|+e≤δ := by dsimp [e] at ht ⊢;linarith
    have h2 : |(0:ℝ)|+e≤δ := by simp [hle]
    have hA := hTranslate δ e t (c z) he h1 (hc z)
    have hB := hTranslate δ e 0 (c (c z t)) he h2 (hc (c z t))
    have heq := hUnique e _ _ he hA hB (by simp [hc0])
    have hs' : s∈Ioo (-e) e := abs_lt.mp hs
    have h := heq hs'
    simpa [φ,add_comm t s] using h
  let P : ActualUniformLocalFlow S := ⟨e,he,φ,hc0,hAdd⟩
  exact ⟨P,rfl,hc⟩

end
end HomogeneousRanders
