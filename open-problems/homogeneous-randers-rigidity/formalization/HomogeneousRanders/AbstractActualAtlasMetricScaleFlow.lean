import HomogeneousRanders.AbstractActualAtlasMetricScaleState

/-! The actual geodesic flow reparametrization when the Finsler
norm is multiplied by a positive constant. Unit velocities are
divided by that scalar; the geodesic clock is slowed by exactly
the same factor. This is checked in the original canonical spray
equations in every actual chart. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I) (s : ℝ) (hs : 0<s)
local notation "B" => abstractActualScaledAtlas A s hs

theorem abstractActualScaledGeodesicAt
    (γ : ℝ→AbstractManifoldUnitState A) (t : ℝ)
    (hγ : AbstractAtlasGeodesicAt A γ (s⁻¹*t)) :
    AbstractAtlasGeodesicAt B (fun r=>abstractActualScaledUnit A s hs (γ (s⁻¹*r))) t := by
  let a := s⁻¹
  let c := fun r=>abstractActualScaledUnit A s hs (γ (a*r))
  have ha : 0<a := inv_pos.mpr hs
  have hτ : HasDerivAt (fun r : ℝ=>a*r) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  have hc : ContinuousAt c t :=
    (abstractActualScaledUnitContinuous A s hs).continuousAt.comp (hγ.1.comp hτ.continuousAt)
  refine ⟨hc,?_⟩
  intro i hi
  have hb : abstractUnitStateBase B (c t)=abstractUnitStateBase A (γ (a*t)) :=
    abstractActualScaledTangentBase A s hs s⁻¹ (γ (a*t)).val
  have hi' : abstractUnitStateBase A (γ (a*t))∈(A.chart i).source := by
    rwa [←hb]
  obtain ⟨hq,hv⟩ := hγ.2 i hi'
  have hNear : ∀ᶠ r in nhds t,abstractUnitStateBase A (γ (a*r))∈(A.chart i).source :=
    ((abstractUnitStateBaseContinuous A).continuousAt.comp (hγ.1.comp hτ.continuousAt)).eventually
      ((A.chart i).open_source.mem_nhds hi')
  have hpos : (fun r=>abstractStatePosition B i (c r))=ᶠ[nhds t]
      (fun r=>abstractStatePosition A i (γ (a*r))) := by
    filter_upwards [hNear] with r hr
    exact (abstractActualScaledUnitCoordinate A s hs (γ (a*r)) i hr).2.1
  have hvel : (fun r=>abstractStateVelocity B i (c r))=ᶠ[nhds t]
      (fun r=>a • abstractStateVelocity A i (γ (a*r))) := by
    filter_upwards [hNear] with r hr
    exact (abstractActualScaledUnitCoordinate A s hs (γ (a*r)) i hr).2.2
  have hq' := hq.scomp t hτ
  have hv' := (hv.scomp t hτ).const_smul a
  have hS := abstractActualScaledAtlasSpray A s hs i
    (abstractStatePosition A i (γ (a*t))) (a • abstractStateVelocity A i (γ (a*t)))
    (abstractUnitStateSlit A i (γ (a*t)) hi').1
    (smul_ne_zero ha.ne' (abstractUnitStateSlit A i (γ (a*t)) hi').2)
  rw [abstractAtlasSprayScale A i _ _ (abstractUnitStateSlit A i (γ (a*t)) hi').1
    (abstractUnitStateSlit A i (γ (a*t)) hi').2 a ha] at hS
  constructor
  · rw [hvel.eq_of_nhds]
    exact hq'.congr_of_eventuallyEq hpos
  · have he : a • (a • ((-2:ℝ) • spray (abstractAtlasEnergy A i)
      (abstractStatePosition A i (γ (a*t))) (abstractStateVelocity A i (γ (a*t)))))=
      (-2:ℝ) • spray (abstractAtlasEnergy B i)
        (abstractStatePosition B i (c t)) (abstractStateVelocity B i (c t)) := by
      rw [hpos.eq_of_nhds,hvel.eq_of_nhds,hS]
      simp only [smul_smul]
      congr 1
      ring
    exact (he ▸ hv').congr_of_eventuallyEq hvel

def abstractActualScaledCompleteFlow (G : AbstractActualCompleteFlow (AbstractAtlasGeo A)) :
    AbstractActualCompleteFlow (AbstractAtlasGeo B) where
  flow := fun t z=>abstractActualScaledUnit A s hs
    (G.flow (s⁻¹*t) (abstractActualUnscaledUnit A s hs z))
  initial := by intro z;rw [mul_zero,G.initial,abstractActualScaledUnitRightInverse]
  groupLaw := by
    intro t r z
    rw [mul_add,G.groupLaw,abstractActualScaledUnitLeftInverse]
  radius := 1
  positive := by norm_num
  actualAtEveryTime := by
    intro t z r hr
    let x := abstractActualUnscaledUnit A s hs z
    let c := fun τ=>abstractActualScaledUnit A s hs (G.flow (s⁻¹*τ) x)
    have h := abstractActualScaledGeodesicAt A s hs (fun τ=>G.flow τ x) (t+r)
      (abstractAtlasCompleteFlowGlobalGeodesic A G x (s⁻¹*(t+r)))
    have hτ : HasDerivAt (fun u : ℝ=>t+u) 1 r := (hasDerivAt_id r).const_add t
    refine ⟨h.1.comp hτ.continuousAt,?_⟩
    intro i hi
    obtain ⟨hq,hv⟩ := h.2 i hi
    exact ⟨by simpa using hq.scomp r hτ,by simpa using hv.scomp r hτ⟩

theorem abstractActualScaledFlowOver (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
    (z : AbstractManifoldUnitState A) (t : ℝ) :
    (abstractActualScaledCompleteFlow A s hs G).flow t (abstractActualScaledUnit A s hs z)=
      abstractActualScaledUnit A s hs (G.flow (s⁻¹*t) z) := by
  change abstractActualScaledUnit A s hs (G.flow (s⁻¹*t)
    (abstractActualUnscaledUnit A s hs (abstractActualScaledUnit A s hs z)))=_
  rw [abstractActualScaledUnitLeftInverse]

end
end HomogeneousRanders
