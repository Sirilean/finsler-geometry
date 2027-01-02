import HomogeneousRanders.ActualNormalKillingJacobi
import Mathlib.Analysis.ODE.PicardLindelof

/-!
# Actual local smooth vector-field solutions

Use the public Mathlib Picard--Lindelöf existence theorem for a C¹
autonomous vector field. Adjoin the time coordinate to obtain the
required nonautonomous scalar and parallel-transport equations.
No flow of the original metric is assumed away from the domain of
the smooth canonical spray.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem zeroDerivativeOnInterval (f : ℝ → ℝ) (a b : ℝ) (hab : a≤b)
    (h : ∀ t∈Set.Icc a b, HasDerivAt f 0 t) :
    f a=f b := by
  rcases eq_or_lt_of_le hab with he|hlt
  · rw [he]
  have hc : ContinuousOn f (Set.Icc a b) := fun t ht => (h t ht).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ f (Set.Ioo a b) := fun t ht =>
    (h t ⟨ht.1.le,ht.2.le⟩).differentiableAt.differentiableWithinAt
  obtain ⟨r,hr,he⟩ := exists_deriv_eq_slope f hlt hc hd
  rw [(h r ⟨hr.1.le,hr.2.le⟩).deriv] at he
  have hz : f b-f a=0 := (div_eq_zero_iff.mp he.symm).resolve_right (ne_of_gt (sub_pos.mpr hlt))
  linarith

/-- Recover the genuine clock from its unit derivative on a
symmetric neighborhood. -/
theorem localClockIdentity (τ : ℝ → ℝ) (ε : ℝ)
    (hε : 0<ε) (hτ0 : τ 0=0)
    (hτ : ∀ t∈Set.Ioo (-ε) ε, HasDerivAt τ 1 t) :
    ∀ t∈Set.Ioo (-ε) ε, τ t=t := by
  intro t ht
  let f := fun s => τ s-s
  have hfd : ∀ s∈Set.Ioo (-ε) ε, HasDerivAt f 0 s := by
    intro s hs
    simpa using (hτ s hs).sub (hasDerivAt_id s)
  have h0 : (0:ℝ)∈Set.Ioo (-ε) ε := ⟨by linarith,hε⟩
  by_cases h : 0≤t
  · have he := zeroDerivativeOnInterval f 0 t h
      (fun s hs => hfd s ⟨h0.1.trans_le hs.1,hs.2.trans_lt ht.2⟩)
    unfold f at he
    rw [hτ0,sub_zero] at he
    linarith
  · have he := zeroDerivativeOnInterval f t 0 (le_of_not_ge h)
      (fun s hs => hfd s ⟨ht.1.trans_le hs.1,hs.2.trans_lt h0.2⟩)
    unfold f at he
    rw [hτ0,sub_zero] at he
    linarith

/-- A local nonautonomous solution follows by the autonomous clock
extension. The original public Mathlib theorem is
ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀. -/
theorem localNonautonomousSolution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → E) (u₀ : E)
    (hf : ContDiffAt ℝ 1 (Function.uncurry f) (0,u₀)) :
    ∃ u : ℝ → E, u 0=u₀ ∧ ∃ ε>0,
      ∀ t∈Set.Ioo (-ε) ε, HasDerivAt u (f t (u t)) t := by
  let A := fun z : ℝ × E => ((1:ℝ),f z.1 z.2)
  have hA : ContDiffAt ℝ 1 A (0,u₀) := contDiffAt_const.prodMk hf
  obtain ⟨γ,hγ0,ε,hε,hγ⟩ :=
    hA.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  let τ := fun t => (γ t).1
  let u := fun t => (γ t).2
  have hτ0 : τ 0=0 := congrArg Prod.fst hγ0
  have hu0 : u 0=u₀ := congrArg Prod.snd hγ0
  have hτ : ∀ t∈Set.Ioo (-ε) ε, HasDerivAt τ 1 t := by
    intro t ht
    have h := hγ t (by simpa using ht)
    exact (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt t h
  have hclock := localClockIdentity τ ε hε hτ0 hτ
  refine ⟨u,hu0,ε,hε,?_⟩
  intro t ht
  have h := hγ t (by simpa using ht)
  have hu := (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt t h
  change HasDerivAt u (f (τ t) (u t)) t at hu
  rwa [hclock t ht] at hu

/-- Local existence in actual chart coordinates of the canonical
spray. The original unit-energy and global completeness steps
remain separate from this local ODE theorem. -/
theorem actualLocalCanonicalGeodesicSolution {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (q v : Vec (Fin n))
    (hq : q∈C.U) (hv : v≠0) :
    ∃ (Q V : ℝ → Vec (Fin n)), Q 0=q ∧ V 0=v ∧ ∃ ε>0,
      ∀ t∈Set.Ioo (-ε) ε,
      HasDerivAt Q (V t) t ∧ HasDerivAt V ((-2:ℝ) • spray (chartEnergy F C) (Q t) (V t)) t := by
  let L := chartEnergy F C
  let A := fun z : Vec (Fin n) × Vec (Fin n) => (z.2,(-2:ℝ) • spray L z.1 z.2)
  have hs := actualCanonicalSpraySmooth F C q v hq hv
  have hA : ContDiffAt ℝ 1 A (q,v) :=
    (contDiffAt_snd.prodMk (hs.const_smul (-2:ℝ))).of_le (by simp)
  obtain ⟨γ,hγ0,ε,hε,hγ⟩ :=
    hA.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  refine ⟨fun t => (γ t).1,fun t => (γ t).2,
    congrArg Prod.fst hγ0,congrArg Prod.snd hγ0,ε,hε,?_⟩
  intro t ht
  have h := hγ t (by simpa using ht)
  exact ⟨(ContinuousLinearMap.fst ℝ (Vec (Fin n)) (Vec (Fin n))).hasFDerivAt.comp_hasDerivAt t h,
    (ContinuousLinearMap.snd ℝ (Vec (Fin n)) (Vec (Fin n))).hasFDerivAt.comp_hasDerivAt t h⟩

end
end HomogeneousRanders
