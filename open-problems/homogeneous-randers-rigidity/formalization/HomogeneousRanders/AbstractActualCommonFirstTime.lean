import HomogeneousRanders.AbstractActualFirstTimeLocalLevel
import HomogeneousRanders.AbstractConstantFlagEndpoint

/-! A genuine positive first conjugate time in one unit direction
is the first conjugate time in every direction at that base point.
The true indicatrix is path connected and the first-time level is
both open (rank obstruction) and closed (registered joint phase). -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))

theorem abstractActualCommonFirstTimeAtBase
    (hn : 3≤n) (hK : AbstractAtlasScalarFlag A) (i : I) (q : (A.chart i).target)
    (fallback : AbstractManifoldUnitState A)
    (u₀ : AbstractGaugeUnit (abstractAtlasGauge A i q)) (T : ℝ)
    (hT : AbstractAtlasFirstConjugateAt A
      (fun r=>G.flow r (abstractActualVariableNormalizedState A i fallback (q.val,u₀.val))) T) :
    ∀ u : AbstractGaugeUnit (abstractAtlasGauge A i q),AbstractAtlasFirstConjugateAt A
      (fun r=>G.flow r (abstractActualVariableNormalizedState A i fallback (q.val,u.val))) T := by
  let Q := AbstractGaugeUnit (abstractAtlasGauge A i q)
  letI : PathConnectedSpace Q := abstractGaugeUnitPathConnected (by omega) (abstractAtlasGauge A i q)
  let c := abstractActualVariableNormalizedState A i fallback
  let p := fun u : Q=>(q.val,u.val)
  let S : Set Q := {u | AbstractAtlasFirstConjugateAt A (fun r=>G.flow r (c (p u))) T}
  have hS₀ : u₀∈S := hT
  have hunit : ∀ u : Q,A.norm i q.val u.val=1 := fun u=>u.property
  have hnz : ∀ u : Q,u.val≠0 := by
    intro u hu
    have h := hunit u
    rw [hu,A.normZero i q.val q.property] at h
    norm_num at h
  have hSo : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    have h := abstractActualFirstTimeLocallyConstant A G hn hK i fallback q.val u.val
      q.property (hnz u) (hunit u) T hu
    filter_upwards [continuous_subtype_val.continuousAt.eventually h] with w hw
    exact hw (hunit w)
  have hScOpen : IsOpen Sᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    obtain ⟨F,hF,hEq⟩ := abstractActualFirstTimeLocalLevel A G (by omega) hK i fallback (p u)
      ⟨q.property,hnz u⟩ T hT.1
    have hNZ : F (p u)≠Real.pi := by
      intro he
      exact hu (hEq.self_of_nhds.mpr he)
    have hp : Continuous p := continuous_const.prodMk continuous_subtype_val
    have hFc : ContinuousAt (F∘p) u := hF.continuousAt.comp hp.continuousAt
    filter_upwards [hp.continuousAt.eventually hEq,hFc.eventually_ne hNZ] with w hw hne
    exact fun h=>hne (hw.mp h)
  have hSc : IsClosed S := by simpa using hScOpen.isClosed_compl
  have hS : S=univ := IsClopen.eq_univ ⟨hSc,hSo⟩ ⟨u₀,hS₀⟩
  intro u
  exact show u∈S from by rw [hS];exact mem_univ _

end
end HomogeneousRanders
