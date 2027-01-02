import HomogeneousRanders.AbstractAtlasIsometryFlowTransport

/-! The actual general Finsler atlas now meets every premise of
the constructive uniform completeness theorem: compact actual
unit fibre, true local canonical spray solutions, derivative
isometry lift transport, autonomous translation and local
uniqueness. Completeness is a theorem of this metric data. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)

def AbstractAtlasHomogeneous : Prop :=
  ∀ x y : M,∃ D : AbstractAtlasIsometry A,D.base x=y

theorem abstractAtlasGeoTranslate (d r s : ℝ) (c : ℝ→AbstractManifoldUnitState A)
    (hr : 0<r) (hbound : |s|+r≤d) (hc : AbstractAtlasGeo A d c) :
    AbstractAtlasGeo A r (fun t=>c (s+t)) := by
  have _radius := hr
  have _baseHausdorff : T2Space M := inferInstance
  intro t ht
  have hst : |s+t|<d :=
    (abs_add_le s t).trans_lt (lt_of_lt_of_le (add_lt_add_left (abs_lt.mpr ht) _) hbound)
  have h := hc (s+t) (abs_lt.mp hst)
  have htime : HasDerivAt (fun w : ℝ=>s+w) 1 t := by
    simpa using (hasDerivAt_const t s).add (hasDerivAt_id t)
  refine ⟨h.1.comp htime.continuousAt,?_⟩
  intro i hi
  obtain ⟨hq,hv⟩ := h.2 i hi
  exact ⟨by simpa using hq.scomp t htime,by simpa using hv.scomp t htime⟩

theorem abstractAtlasHomogeneousComplete (hn : 1≤n)
    (hH : AbstractAtlasHomogeneous A) (x₀ : M) :
    Nonempty (AbstractActualCompleteFlow (AbstractAtlasGeo A)) := by
  let K := {x : AbstractManifoldUnitState A | abstractUnitStateBase A x=x₀}
  have hK : IsCompact K := abstractUnitStateFibreCompact A hn x₀
  have hTransport :
      ∀ y : AbstractManifoldUnitState A,∃ x∈K,
        ∃ T : AbstractManifoldUnitState A≃AbstractManifoldUnitState A,T x=y ∧
          ∀ d c,AbstractAtlasGeo A d c→AbstractAtlasGeo A d (T∘c) := by
    intro y
    obtain ⟨D,hD⟩ := hH x₀ (abstractUnitStateBase A y)
    let E := abstractAtlasIsometryInverse A D
    let x := abstractAtlasUnitLift A E y
    have hx : x∈K := by
      change abstractUnitStateBase A (abstractAtlasUnitLift A E y)=x₀
      rw [abstractAtlasUnitLiftBase,show E.base=D.base.symm from rfl,←hD,D.base.symm_apply_apply]
    exact ⟨x,hx,abstractAtlasUnitLiftEquiv A D,abstractAtlasUnitLiftRightInverse A D y,
      abstractAtlasIsometryGeoTransport A D⟩
  exact abstractHomogeneousTwoSidedComplete K hK (AbstractAtlasGeo A)
    (abstractAtlasGeoRestrict A)
    (fun x _=>abstractAtlasActualLocalExistence A x)
    hTransport (abstractAtlasGeoTranslate A) (abstractAtlasGeoUnique A) (abstractAtlasGeoCongr A)

theorem abstractAtlasCompleteFlowContinuous
    (G : AbstractActualCompleteFlow (AbstractAtlasGeo A)) (x : AbstractManifoldUnitState A) :
    Continuous (fun t=>G.flow t x) := by
  have _topology : T2Space M := inferInstance
  apply continuous_iff_continuousAt.mpr
  intro t
  have h := (G.actualAtEveryTime t x 0 ⟨by linarith [G.positive],G.positive⟩).1
  have hc : ContinuousAt (fun s : ℝ=>s-t) t := continuous_id.continuousAt.sub continuousAt_const
  have ht : ContinuousAt (fun s => G.flow (t+s) x) (t-t) := by simpa using h
  have hd : ContinuousAt (fun s : ℝ=>G.flow (t+(s-t)) x) t := ht.comp (f:=fun s : ℝ=>s-t) hc
  have he : (fun s : ℝ=>G.flow (t+(s-t)) x)=(fun s=>G.flow s x) := by
    funext s
    congr 1
    ring
  rwa [he] at hd

theorem abstractAtlasCompleteFlowGlobalGeodesic
    (G : AbstractActualCompleteFlow (AbstractAtlasGeo A)) (x : AbstractManifoldUnitState A) :
    AbstractAtlasGlobalUnitGeodesic A (fun t=>G.flow t x) := by
  intro t
  have h := G.actualAtEveryTime t x 0 ⟨by linarith [G.positive],G.positive⟩
  refine ⟨(abstractAtlasCompleteFlowContinuous A G x).continuousAt,?_⟩
  intro i hi
  obtain ⟨hq,hv⟩ := h.2 i (by simpa using hi)
  have htime : HasDerivAt (fun s : ℝ=>s-t) 1 t := by
    simpa using (hasDerivAt_id t).sub_const t
  have hq' := hq.scomp_of_eq t htime (by simp)
  have hv' := hv.scomp_of_eq t htime (by simp)
  have he (s:ℝ) : t+(s-t)=s := by ring
  simp only [Function.comp_def,he,one_smul,add_zero] at hq' hv'
  exact ⟨hq',hv'⟩

end
end HomogeneousRanders
