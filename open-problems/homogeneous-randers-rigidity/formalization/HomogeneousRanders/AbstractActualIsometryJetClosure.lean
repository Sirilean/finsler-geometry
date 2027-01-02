import HomogeneousRanders.AbstractActualIsometryGroup

/-! Compact pointwise closure of the actual actions on all unit
tangent states. Limit fields preserve base fibres and commute
with the actual complete geodesic flow, since these are closed
relations in the compact Hausdorff unit bundle. At each actual
chart the image of every unit tangent is the value of the
single limiting linear map recovered from the normalized
coordinate basis. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped BigOperators ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
local notation "S" => AbstractManifoldUnitState A

abbrev AbstractActualUnitJetField := S→S

def abstractActualIsometryUnitField (D : AbstractActualIsometryGroup A) : AbstractActualUnitJetField A :=
  abstractAtlasUnitLift A (abstractActualIsometryRepresentative A D)

def abstractActualUnitJetClosure : Set (AbstractActualUnitJetField A) :=
  closure (range (abstractActualIsometryUnitField A))

theorem abstractActualUnitJetClosureCompact [CompactSpace M] (hn : 1≤n) :
    IsCompact (abstractActualUnitJetClosure A) := by
  letI : CompactSpace S := abstractActualCompactUnitBundle A hn
  exact isClosed_closure.isCompact

theorem abstractActualUnitJetClosureBaseFibres
    (J : AbstractActualUnitJetField A) (hJ : J∈abstractActualUnitJetClosure A)
    (u v : S) (he : abstractUnitStateBase A u=abstractUnitStateBase A v) :
    abstractUnitStateBase A (J u)=abstractUnitStateBase A (J v) := by
  let C : Set (AbstractActualUnitJetField A) :=
    {L | abstractUnitStateBase A (L u)=abstractUnitStateBase A (L v)}
  have hC : IsClosed C := isClosed_eq
    ((abstractUnitStateBaseContinuous A).comp (continuous_apply u))
    ((abstractUnitStateBaseContinuous A).comp (continuous_apply v))
  have hsub : range (abstractActualIsometryUnitField A)⊆C := by
    rintro L ⟨D,rfl⟩
    unfold C abstractActualIsometryUnitField
    rw [mem_setOf_eq,abstractAtlasUnitLiftBase,abstractAtlasUnitLiftBase,he]
  exact closure_minimal hsub hC hJ

theorem abstractActualUnitJetClosureFlow
    (J : AbstractActualUnitJetField A) (hJ : J∈abstractActualUnitJetClosure A)
    (u : S) (t : ℝ) :
    J (G.flow t u)=G.flow t (J u) := by
  letI := abstractTangentHausdorff A
  let C : Set (AbstractActualUnitJetField A) := {L | L (G.flow t u)=G.flow t (L u)}
  have hcont : Continuous (G.flow t) := continuous_iff_continuousAt.mpr
    (fun z=>(abstractActualFlowGlobalC1 A G t z).1)
  have hC : IsClosed C := isClosed_eq (continuous_apply (G.flow t u)) (hcont.comp (continuous_apply u))
  have hsub : range (abstractActualIsometryUnitField A)⊆C := by
    rintro L ⟨D,rfl⟩
    exact abstractActualIsometryFlowEquivariant A G (abstractActualIsometryRepresentative A D) u t
  exact closure_minimal hsub hC hJ

def abstractActualJetPoint (hn : 1≤n) (J : AbstractActualUnitJetField A) (x : M) : M :=
  abstractUnitStateBase A (J (Classical.choose (abstractActualUnitBaseSurjective A hn x)))

theorem abstractActualJetPointEq (hn : 1≤n)
    (J : AbstractActualUnitJetField A) (hJ : J∈abstractActualUnitJetClosure A) (u : S) :
    abstractActualJetPoint A hn J (abstractUnitStateBase A u)=abstractUnitStateBase A (J u) :=
  abstractActualUnitJetClosureBaseFibres A J hJ _ u
    (Classical.choose_spec (abstractActualUnitBaseSurjective A hn (abstractUnitStateBase A u)))

theorem abstractActualJetPointFlow (hn : 1≤n)
    (J : AbstractActualUnitJetField A) (hJ : J∈abstractActualUnitJetClosure A) (u : S) (t : ℝ) :
    abstractActualJetPoint A hn J (abstractUnitStateBase A (G.flow t u))=
      abstractUnitStateBase A (G.flow t (J u)) := by
  rw [abstractActualJetPointEq A hn J hJ,abstractActualUnitJetClosureFlow A G J hJ]

def abstractActualJetNormalizedBasis (i : I) (q : (A.chart i).target) (k : Fin n) :
    AbstractGaugeUnit (abstractAtlasGauge A i q) :=
  abstractGaugeNormalize (abstractAtlasGauge A i q) (localBasis k)
    ((abstractAtlasGauge A i q).positiveN _ (by intro h;have he:=congrFun h k;simp [localBasis] at he))

def abstractActualJetLinear (J : AbstractActualUnitJetField A) (i j : I) (q : (A.chart i).target) :
    Vec (Fin n)→L[ℝ]Vec (Fin n) :=
  abstractActualJetColumnsCLM n (fun k=>
    A.norm i q.val (localBasis k) • abstractStateVelocity A j
      (J (abstractChartUnitState A i q (abstractActualJetNormalizedBasis A i q k))))

theorem abstractActualJetLinearActual (D : AbstractActualIsometryGroup A)
    (i j : I) (q : (A.chart i).target)
    (hj : D.val ((A.chart i).symm q.val)∈(A.chart j).source) :
    abstractActualJetLinear A (abstractActualIsometryUnitField A D) i j q=
      fderiv ℝ (abstractIsometryCoordinateMap A D.val i j) q.val := by
  let E := abstractActualIsometryRepresentative A D
  have hE : E.base=D.val := abstractActualIsometryRepresentativeBase A D
  unfold abstractActualJetLinear
  have he : (fun k=>A.norm i q.val (localBasis k) • abstractStateVelocity A j
      (abstractActualIsometryUnitField A D (abstractChartUnitState A i q (abstractActualJetNormalizedBasis A i q k))))=
      (fun k=>fderiv ℝ (abstractIsometryCoordinateMap A D.val i j) q.val (localBasis k)) := by
    funext k
    let u := abstractActualJetNormalizedBasis A i q k
    have h := abstractAtlasTangentLiftCoordinate A E i j (abstractChartUnitState A i q u).val
      ((A.chart i).map_target q.property) (by rw [hE];exact hj)
    have hpos : abstractStatePosition A i (abstractChartUnitState A i q u)=q.val := (A.chart i).right_inv q.property
    change abstractStateVelocity A j (abstractActualIsometryUnitField A D (abstractChartUnitState A i q u))=
      fderiv ℝ (abstractIsometryCoordinateMap A E.base i j)
        (abstractStatePosition A i (abstractChartUnitState A i q u))
        (abstractStateVelocity A i (abstractChartUnitState A i q u)) at h
    rw [h,hE,hpos,abstractChartUnitStateVelocity,←map_smul]
    congr 1
    exact abstractGaugeNormalizeReconstruct (abstractAtlasGauge A i q) (localBasis k) _
  rw [he,abstractActualJetColumnsReconstruct]

theorem abstractActualJetLinearContinuousAt (J : AbstractActualUnitJetField A)
    (i j : I) (q : (A.chart i).target)
    (hj : ∀ k,abstractUnitStateBase A (J (abstractChartUnitState A i q (abstractActualJetNormalizedBasis A i q k)))∈
      (A.chart j).source) :
    ContinuousAt (fun K=>abstractActualJetLinear A K i j q) J := by
  apply (abstractActualJetColumnsCLM n).continuous.continuousAt.comp
  apply continuousAt_pi.mpr
  intro k
  exact continuousAt_const.smul
    (ContinuousAt.comp
      (f:=fun L : AbstractActualUnitJetField A=>L (abstractChartUnitState A i q (abstractActualJetNormalizedBasis A i q k)))
      (g:=abstractStateVelocity A j)
      (abstractStatePhaseCoordinatesContinuousAt A j _ (hj k)).snd
      (continuous_apply _).continuousAt)

theorem abstractActualJetUnitCoordinate (hn : 1≤n)
    (J : AbstractActualUnitJetField A) (hJ : J∈abstractActualUnitJetClosure A)
    (i j : I) (q : (A.chart i).target)
    (hj : abstractActualJetPoint A hn J ((A.chart i).symm q.val)∈(A.chart j).source)
    (u : AbstractGaugeUnit (abstractAtlasGauge A i q)) :
    abstractStateVelocity A j (J (abstractChartUnitState A i q u))=
      abstractActualJetLinear A J i j q u.val := by
  let R := range (abstractActualIsometryUnitField A)
  let F := nhdsWithin J R
  have hF : NeBot F := mem_closure_iff_nhdsWithin_neBot.mp hJ
  letI := hF
  have hbase : ∀ v : AbstractGaugeUnit (abstractAtlasGauge A i q),
      abstractUnitStateBase A (J (abstractChartUnitState A i q v))∈(A.chart j).source := by
    intro v
    rw [←abstractActualJetPointEq A hn J hJ,abstractChartUnitStateBase]
    exact hj
  have hL := abstractActualJetLinearContinuousAt A J i j q (fun k=>hbase _)
  have hV : ContinuousAt (fun L : AbstractActualUnitJetField A=>
      abstractStateVelocity A j (L (abstractChartUnitState A i q u))) J :=
    ContinuousAt.comp
      (f:=fun L : AbstractActualUnitJetField A=>L (abstractChartUnitState A i q u))
      (g:=abstractStateVelocity A j)
      (abstractStatePhaseCoordinatesContinuousAt A j _ (hbase u)).snd
      (continuous_apply _).continuousAt
  have hB : ContinuousAt (fun L : AbstractActualUnitJetField A=>
      abstractUnitStateBase A (L (abstractChartUnitState A i q u))) J :=
    ContinuousAt.comp (g:=abstractUnitStateBase A)
      (f:=fun L : AbstractActualUnitJetField A=>L (abstractChartUnitState A i q u))
      (abstractUnitStateBaseContinuous A).continuousAt (continuous_apply _).continuousAt
  have hA : ∀ᶠ L in F,abstractUnitStateBase A (L (abstractChartUnitState A i q u))∈(A.chart j).source :=
    (hB.eventually ((A.chart j).open_source.mem_nhds (hbase u))).filter_mono nhdsWithin_le_nhds
  have he : (fun L : AbstractActualUnitJetField A=>abstractStateVelocity A j (L (abstractChartUnitState A i q u)))=ᶠ[F]
      (fun L=>abstractActualJetLinear A L i j q u.val) := by
    filter_upwards [self_mem_nhdsWithin,hA] with L hL hsrc
    obtain ⟨D,rfl⟩ := hL
    have hD : D.val ((A.chart i).symm q.val)∈(A.chart j).source := by
      unfold abstractActualIsometryUnitField at hsrc
      rwa [abstractAtlasUnitLiftBase,abstractActualIsometryRepresentativeBase,abstractChartUnitStateBase] at hsrc
    rw [abstractActualJetLinearActual A D i j q hD]
    let E := abstractActualIsometryRepresentative A D
    have h := abstractAtlasTangentLiftCoordinate A E i j (abstractChartUnitState A i q u).val
      ((A.chart i).map_target q.property) (by rw [abstractActualIsometryRepresentativeBase];exact hD)
    change abstractStateVelocity A j (abstractActualIsometryUnitField A D (abstractChartUnitState A i q u))=
      fderiv ℝ (abstractIsometryCoordinateMap A E.base i j)
      (abstractStatePosition A i (abstractChartUnitState A i q u))
      (abstractStateVelocity A i (abstractChartUnitState A i q u)) at h
    simpa [E,abstractActualIsometryRepresentativeBase,abstractChartUnitStateVelocity,abstractStatePosition,
      abstractChartUnitStateBase,(A.chart i).right_inv q.property] using h
  exact tendsto_nhds_unique (hV.tendsto.mono_left nhdsWithin_le_nhds)
    (((hL.clm_apply continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds).congr' he.symm)

end
end HomogeneousRanders
