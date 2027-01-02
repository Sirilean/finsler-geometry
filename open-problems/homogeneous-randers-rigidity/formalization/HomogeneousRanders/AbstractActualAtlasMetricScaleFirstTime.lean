import HomogeneousRanders.AbstractActualCurvatureVelocityScale
import HomogeneousRanders.AbstractActualBackwardScalarFirstTime

/-! The actual scalar coefficient along the scaled unit flow is
s⁻² times the original coefficient at time t/s. The normalized
scalar Jacobi solution is s*g(t/s), so all conjugate times, and
in particular the earliest positive one, scale exactly by s. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff BigOperators
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I) (s : ℝ) (hs : 0<s)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
local notation "B" => abstractActualScaledAtlas A s hs
local notation "F" => abstractActualScaledCompleteFlow A s hs G

include G in
theorem abstractActualScaledScalarState (hn : 2≤n) (hK : AbstractAtlasScalarFlag A)
    (z : AbstractManifoldUnitState A) :
    abstractActualStateScalar B (abstractActualScaledUnit A s hs z)=
      s⁻¹^2*abstractActualStateScalar A z := by
  obtain ⟨i,hi⟩ := A.cover (abstractUnitStateBase A z)
  have hCoord := abstractActualScaledUnitCoordinate A s hs z i hi
  have hSource : abstractUnitStateBase B (abstractActualScaledUnit A s hs z)∈((B).chart i).source := by
    rw [hCoord.1];exact hi
  rw [abstractActualStateScalarRegistration B F hn (abstractActualScaledAtlasScalarFlag A s hs hK) _ i hSource,
    abstractActualStateScalarRegistration A G hn hK z i hi,hCoord.2.1,hCoord.2.2]
  let q := abstractStatePosition A i z
  let v := abstractStateVelocity A i z
  have hq := (abstractUnitStateSlit A i z hi).1
  have hv := (abstractUnitStateSlit A i z hi).2
  change abstractAtlasScalarTrace B i q (s⁻¹ • v) = s⁻¹^2 * abstractAtlasScalarTrace A i q v
  unfold abstractAtlasScalarTrace
  rw [abstractActualScaledAtlasCurvature A s hs i q (s⁻¹ • v) hq (smul_ne_zero (inv_ne_zero hs.ne') hv),
    abstractActualCurvatureVelocityScale A i q v hq hv s⁻¹ (inv_pos.mpr hs)]
  simp only [Matrix.smul_apply,smul_eq_mul,←Finset.mul_sum]
  ring

theorem abstractActualScaledScalarFlow (hn : 2≤n) (hK : AbstractAtlasScalarFlag A)
    (z : AbstractManifoldUnitState A) (t : ℝ) :
    abstractActualStateScalar B ((F).flow t (abstractActualScaledUnit A s hs z))=
      s⁻¹^2*abstractActualStateScalar A (G.flow (s⁻¹*t) z) := by
  rw [abstractActualScaledFlowOver A s hs G z t]
  exact abstractActualScaledScalarState A s hs G hn hK _

theorem abstractActualScaledConjugateIff (hn : 2≤n) (hK : AbstractAtlasScalarFlag A)
    (z : AbstractManifoldUnitState A) (t : ℝ) :
    AbstractAtlasConjugateAt B (fun r=>(F).flow r (abstractActualScaledUnit A s hs z)) t↔
      AbstractAtlasConjugateAt A (fun r=>G.flow r z) (s⁻¹*t) := by
  let κ := fun t=>abstractActualStateScalar A (G.flow t z)
  let lam := fun t=>abstractActualStateScalar B ((F).flow t (abstractActualScaledUnit A s hs z))
  have hlam : ∀ t,lam t=s⁻¹^2*κ (s⁻¹*t) :=
    abstractActualScaledScalarFlow A s hs G hn hK z
  obtain ⟨f,fp,g,gp,hf0,hfp0,hg0,hgp0,hf,hfp,hg,hgp,hW,hIff⟩ :=
    abstractActualScalarConjugateIff A G hn hK z
  obtain ⟨f₁,fp₁,g₁,gp₁,hf₁0,hfp₁0,hg₁0,hgp₁0,hf₁,hfp₁,hg₁,hgp₁,hW₁,hIff₁⟩ :=
    abstractActualScalarConjugateIff B F hn (abstractActualScaledAtlasScalarFlag A s hs hK)
      (abstractActualScaledUnit A s hs z)
  let u := fun t=>s*g (s⁻¹*t)
  let up := fun t=>gp (s⁻¹*t)
  have hu0 : u 0=0 := by simp [u,hg0]
  have hup0 : up 0=1 := by simp [up,hgp0]
  have htime (r : ℝ) : HasDerivAt (fun t : ℝ=>s⁻¹*t) s⁻¹ r := by
    simpa using (hasDerivAt_id r).const_mul s⁻¹
  have hu : ∀ r,HasDerivAt u (up r) r := by
    intro r
    have h := ((hg (s⁻¹*r)).scomp r (htime r)).const_mul s
    have hEq : s * (s⁻¹ * gp (s⁻¹*r)) = up r := by
      change s * (s⁻¹ * gp (s⁻¹*r)) = gp (s⁻¹*r)
      rw [←mul_assoc,mul_inv_cancel₀ hs.ne',one_mul]
    change HasDerivAt u (s * (s⁻¹ * gp (s⁻¹*r))) r at h
    rwa [hEq] at h
  have hup : ∀ r,HasDerivAt up (-lam r*u r) r := by
    intro r
    have h := (hgp (s⁻¹*r)).scomp r (htime r)
    have hEq : s⁻¹ * (-κ (s⁻¹*r) * g (s⁻¹*r)) = -lam r*u r := by
      rw [hlam]
      unfold u
      field_simp [hs.ne']
    change HasDerivAt up (s⁻¹ * (-κ (s⁻¹*r) * g (s⁻¹*r))) r at h
    rwa [hEq] at h
  have he := scalarJacobiNormalizedSolutionUnique lam f₁ fp₁ g₁ gp₁ u up hf₁0 hfp₁0 hg₁0 hgp₁0
    hu0 hup0 hf₁ hfp₁ hg₁ hgp₁ hu hup hW₁ t
  change AbstractAtlasConjugateAt B (fun r=>(F).flow r (abstractActualScaledUnit A s hs z)) t ↔
    AbstractAtlasConjugateAt A (fun r=>G.flow r z) (s⁻¹*t)
  rw [hIff₁ t,hIff (s⁻¹*t),←he]
  change s*g (s⁻¹*t)=0↔g (s⁻¹*t)=0
  exact mul_eq_zero_iff_left hs.ne'

theorem abstractActualScaledFirstConjugateIff (hn : 2≤n) (hK : AbstractAtlasScalarFlag A)
    (z : AbstractManifoldUnitState A) (T : ℝ) :
    AbstractAtlasFirstConjugateAt B (fun r=>(F).flow r (abstractActualScaledUnit A s hs z)) (s*T)↔
      AbstractAtlasFirstConjugateAt A (fun r=>G.flow r z) T := by
  have htime : s⁻¹*(s*T)=T := by rw [←mul_assoc,inv_mul_cancel₀ hs.ne',one_mul]
  unfold AbstractAtlasFirstConjugateAt
  rw [abstractActualScaledConjugateIff A s hs G hn hK z (s*T),htime]
  constructor
  · rintro ⟨hpos,hroot,hNo⟩
    refine ⟨(mul_pos_iff_of_pos_left hs).1 hpos,hroot,?_⟩
    intro r hr hrt hc
    have hp : 0<s*r := mul_pos hs hr
    have hlt : s*r<s*T := mul_lt_mul_of_pos_left hrt hs
    apply hNo (s*r) hp hlt
    apply (abstractActualScaledConjugateIff A s hs G hn hK z (s*r)).2
    rwa [←mul_assoc,inv_mul_cancel₀ hs.ne',one_mul]
  · rintro ⟨hpos,hroot,hNo⟩
    refine ⟨mul_pos hs hpos,hroot,?_⟩
    intro r hr hrt hc
    apply hNo (s⁻¹*r) (mul_pos (inv_pos.mpr hs) hr)
      (by have hh:=mul_lt_mul_of_pos_left hrt (inv_pos.mpr hs);rwa [htime] at hh)
    exact (abstractActualScaledConjugateIff A s hs G hn hK z r).1 hc

theorem abstractActualAtlasFirstTimeNormalize (hn : 2≤n) (hK : AbstractAtlasScalarFlag A)
    (z : AbstractManifoldUnitState A) (T : ℝ)
    (hT : AbstractAtlasFirstConjugateAt A (fun r=>G.flow r z) T) :
    let s₀ := Real.pi/T
    let hs₀ : 0<s₀ := div_pos Real.pi_pos hT.1
    AbstractAtlasFirstConjugateAt (abstractActualScaledAtlas A s₀ hs₀)
      (fun r=>(abstractActualScaledCompleteFlow A s₀ hs₀ G).flow r
        (abstractActualScaledUnit A s₀ hs₀ z)) Real.pi := by
  dsimp
  have hs₀ := div_pos Real.pi_pos hT.1
  have ht : Real.pi/T*T=Real.pi := div_mul_cancel₀ _ hT.1.ne'
  have hh := (abstractActualScaledFirstConjugateIff A (Real.pi/T) hs₀ G hn hK z T).2 hT
  have he : AbstractAtlasFirstConjugateAt (abstractActualScaledAtlas A (Real.pi/T) hs₀)
      (fun r=>(abstractActualScaledCompleteFlow A (Real.pi/T) hs₀ G).flow r
        (abstractActualScaledUnit A (Real.pi/T) hs₀ z)) ((Real.pi/T)*T) ↔
    AbstractAtlasFirstConjugateAt (abstractActualScaledAtlas A (Real.pi/T) hs₀)
      (fun r=>(abstractActualScaledCompleteFlow A (Real.pi/T) hs₀ G).flow r
        (abstractActualScaledUnit A (Real.pi/T) hs₀ z)) Real.pi :=
    Iff.of_eq (congrArg (AbstractAtlasFirstConjugateAt (abstractActualScaledAtlas A (Real.pi/T) hs₀)
      (fun r=>(abstractActualScaledCompleteFlow A (Real.pi/T) hs₀ G).flow r
        (abstractActualScaledUnit A (Real.pi/T) hs₀ z))) ht)
  exact he.mp hh

end
end HomogeneousRanders
