import HomogeneousRanders.ChartHessian

/-!
# Common first-zero continuation for scalar Jacobi families

The topological propagation is separated from the construction of
the actual smooth geodesic family. The local endpoint argument still
has to prove the first-zero time is locally constant; the closedness
and whole connected indicatrix argument are proved from simple-zero
persistence and continuity.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology

def FirstPositiveZero {P : Type*} (s : P → ℝ → ℝ) (u : P) (T : ℝ) : Prop :=
  0<T ∧ s u T=0 ∧ ∀ t, 0<t → t<T → s u t≠0

/-- If the angular endpoint wedge vanishes for an injective transported
family, dimension at least two forces the entire time differential to
vanish. The independent direction is proved using basis vectors. -/
theorem endpointWedgeAll {n : ℕ} (hn : 2≤n)
    (P : Vec (Fin n) →ₗ[ℝ] Vec (Fin n))
    (hP : Function.Injective P)
    (dT : Vec (Fin n) →ₗ[ℝ] ℝ) (r : ℝ) (hr : r≠0)
    (h : ∀ a b, r • (dT b • P a-dT a • P b)=0) :
    dT=0 := by
  classical
  apply LinearMap.ext
  intro a
  change dT a = 0
  by_contra! ha
  have hw : ∀ b : Vec (Fin n), dT a • b=dT b • a := by
    intro b
    have h0 := (smul_eq_zero.mp (h a b)).resolve_left hr
    have he := sub_eq_zero.mp h0
    apply hP
    simpa only [map_smul] using he.symm
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i≠j := by intro h; have := congrArg Fin.val h; simp [i,j] at this
  have hii := congrFun (hw (localBasis i)) i
  have hij' := congrFun (hw (localBasis i)) j
  have hjj := congrFun (hw (localBasis j)) j
  simp [localBasis,hij.symm] at hii hij' hjj
  have hai : dT (localBasis i)≠0 := by
    intro hzero
    rw [hzero,zero_mul] at hii
    exact ha hii
  have haj : a j=0 := hij'.resolve_left hai
  rw [haj,mul_zero] at hjj
  exact ha hjj

/-- Closedness of the attained first-positive-zero level, from
continuous evaluation and persistent earlier simple roots. -/
theorem firstZeroLevelClosed {P : Type*} [TopologicalSpace P]
    (s : P → ℝ → ℝ) (T : ℝ) (hT : 0<T)
    (hcont : ∀ t, Continuous (fun u => s u t))
    (hpersist : ∀ u t, 0<t → t<T → s u t=0 →
      ∀ᶠ v in nhds u, ∃ τ, 0<τ ∧ τ<T ∧ s v τ=0) :
    IsClosed {u | FirstPositiveZero s u T} := by
  let A : Set P := {u | s u T=0}
  have hA : IsClosed A := isClosed_eq (hcont T) continuous_const
  let B : Set P := {u | ∀ t, 0<t → t<T → s u t≠0}
  have hB : IsClosed B := by
    rw [←isOpen_compl_iff]
    rw [isOpen_iff_mem_nhds]
    intro u hu
    change ¬(∀ t, 0<t → t<T → s u t≠0) at hu
    push_neg at hu
    obtain ⟨t,ht,htT,hzero⟩ := hu
    filter_upwards [hpersist u t ht htT hzero] with v hv
    obtain ⟨τ,hτ,hτT,hζ⟩ := hv
    exact fun h => (h τ hτ hτT) hζ
  have he : {u | FirstPositiveZero s u T}=A∩B := by
    ext u
    change (0<T ∧ s u T=0 ∧ (∀ t, 0<t → t<T → s u t≠0)) ↔ _
    simp [A,B,hT]
  rw [he]
  exact hA.inter hB

/-- On a connected direction space, an attained first-zero level
that is locally constant and has the persistence property is the
unique common first time. This is the exact open-closed step in the
paper, not an assumption of the final Finsler rigidity theorem. -/
theorem commonTimeByConnectedness {P : Type*} [TopologicalSpace P]
    [ConnectedSpace P] (s : P → ℝ → ℝ) (T : ℝ) (u₀ : P)
    (hu₀ : FirstPositiveZero s u₀ T)
    (hcont : ∀ t, Continuous (fun u => s u t))
    (hpersist : ∀ u t, 0<t → t<T → s u t=0 →
      ∀ᶠ v in nhds u, ∃ τ, 0<τ ∧ τ<T ∧ s v τ=0)
    (hloc : ∀ u, FirstPositiveZero s u T →
      ∀ᶠ v in nhds u, FirstPositiveZero s v T) :
    ∀ u, FirstPositiveZero s u T := by
  let A : Set P := {u | FirstPositiveZero s u T}
  have hc : IsClosed A := firstZeroLevelClosed s T hu₀.1 hcont hpersist
  have ho : IsOpen A := isOpen_iff_mem_nhds.mpr (fun u hu => hloc u hu)
  have hclopen : IsClopen A := ⟨hc,ho⟩
  rcases isClopen_iff.mp hclopen with he|he
  · have hu : u₀∈A := hu₀
    rw [he] at hu
    exact False.elim hu
  · intro u
    have hu : u∈A := by rw [he]; exact Set.mem_univ _
    exact hu

end
end HomogeneousRanders
