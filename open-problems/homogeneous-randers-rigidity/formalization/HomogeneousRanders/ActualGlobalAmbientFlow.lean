import HomogeneousRanders.BoundedGlobalODE

/-! The bounded Lipschitz extension solves the ODE globally.
The time set for which the solution belongs to the actual compact
unit tangent locus is both closed and open: openness follows from
the real local unit geodesic and uniqueness. Thus the artificial
extension cannot alter any actual trajectory. Smoothness follows
order by order from the local smooth chart extensions. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ContDiff

theorem actualGlobalAmbientUnitFlow {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n)
    (z : Vec ι × Vec ι) (hz : z∈finslerUnitTangentLocus F) :
    ∃ A : (Vec ι × Vec ι) → Vec ι × Vec ι, ∃ L : NNReal,
      LipschitzWith L A ∧ Set.EqOn (intrinsicAmbientField F hAtlas) A (finslerUnitTangentLocus F) ∧
      ∃ u : ℝ → Vec ι × Vec ι, u 0=z ∧ ContDiff ℝ ∞ u ∧
        ∀ t, u t∈finslerUnitTangentLocus F ∧ HasDerivAt u (A (u t)) t := by
  let K := finslerUnitTangentLocus F
  let f := intrinsicAmbientField F hAtlas
  obtain ⟨A,L,B,hL,hB,hA⟩ := actualBoundedAmbientExtension F hAtlas ⟨z,hz⟩
  obtain ⟨u,hu0,hdu⟩ := boundedLipschitzGlobalODE A L B hL hB z
  have hdiff : Differentiable ℝ u := fun t => (hdu t).differentiableAt
  let S := u ⁻¹' K
  have hclosed : IsClosed S := (actualFinslerUnitTangentCompact F).isClosed.preimage hdiff.continuous
  have hS0 : (0:ℝ)∈S := by change u 0∈K; rwa [hu0]
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨w,hw0,ε,hε,hw⟩ := actualLocalAmbientIntegralCurve F hAtlas (u t) ht
    let W := fun r => w (r-t)
    have hW : ∀ r∈Set.Ioo (t-ε) (t+ε), HasDerivAt W (A (W r)) r ∧ W r∈K := by
      intro r hr
      have hrr : r-t∈Set.Ioo (-ε) ε := ⟨by linarith [hr.1],by linarith [hr.2]⟩
      obtain ⟨hm,hd⟩ := hw (r-t) hrr
      have hda : HasDerivAt w (A (w (r-t))) (r-t) := by
        rwa [hA hm] at hd
      have hclock : HasDerivAt (fun a : ℝ => a-t) 1 r := (hasDerivAt_id r).sub_const t
      exact ⟨by simpa [W] using hda.scomp r hclock,hm⟩
    have hwt : u t=W t := by simpa [W] using hw0.symm
    have he := ODE_solution_unique_of_mem_Ioo (v:=fun (_:ℝ) => A)
      (s:=fun _ => (Set.univ:Set (Vec ι × Vec ι)))
      (fun _ _ => hL.lipschitzOnWith)
      (show t∈Set.Ioo (t-ε) (t+ε) from ⟨by linarith,by linarith⟩)
      (fun r _ => ⟨hdu r,Set.mem_univ _⟩)
      (fun r hr => ⟨(hW r hr).1,Set.mem_univ _⟩) hwt
    filter_upwards [Ioo_mem_nhds (show t-ε<t by linarith) (show t<t+ε by linarith)] with r hr
    change u r∈K
    rw [he hr]
    exact (hW r hr).2
  have hSuniv : S=Set.univ := IsClopen.eq_univ ⟨hclosed,hopen⟩ ⟨0,hS0⟩
  have hmem : ∀ t, u t∈K := by
    intro t
    change t∈S
    rw [hSuniv]
    trivial
  have hfield : ∀ t, HasDerivAt u (f (u t)) t := by
    intro t
    unfold f
    rw [hA (hmem t)]
    exact hdu t
  have hfinite : ∀ m : ℕ, ContDiff ℝ m u := by
    intro m
    induction m with
    | zero => simpa using hdiff.continuous
    | succ m ih =>
      have hd : ContDiff ℝ m (deriv u) := by
        apply contDiff_iff_contDiffAt.mpr
        intro t
        obtain ⟨B,hB,he⟩ := intrinsicAmbientFieldLocalExtension F hAtlas (u t) (hmem t)
        have hnear : ∀ᶠ r in nhds t, f (u r)=B (u r) := by
          filter_upwards [hdiff.continuous.continuousAt.tendsto.eventually he] with r hr
          exact hr (hmem r)
        have hEq : deriv u =ᶠ[nhds t] (fun r => B (u r)) := by
          filter_upwards [hnear] with r hr
          exact (hfield r).deriv.trans hr
        exact ((hB.of_le (WithTop.coe_le_coe.mpr (le_top : (m:ℕ∞) ≤ ⊤))).comp t ih.contDiffAt).congr_of_eventuallyEq hEq
      exact contDiff_succ_iff_deriv.mpr ⟨hdiff,by simp,hd⟩
  refine ⟨A,L,hL,hA,u,hu0,contDiff_infty.mpr hfinite,?_⟩
  exact fun t => ⟨hmem t,hdu t⟩

theorem intrinsicAmbientFieldFirstComponent {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n)
    (z : Vec ι × Vec ι) (hz : z∈finslerUnitTangentLocus F) :
    (intrinsicAmbientField F hAtlas z).1=z.2 := by
  unfold intrinsicAmbientField
  rw [dif_pos hz]
  rfl

end
end HomogeneousRanders
