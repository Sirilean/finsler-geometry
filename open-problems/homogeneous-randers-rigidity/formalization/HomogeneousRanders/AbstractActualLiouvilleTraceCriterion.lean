import HomogeneousRanders.AbstractActualGeodesicTraceIndex
import HomogeneousRanders.AbstractActualContactProbability
import HomogeneousRanders.AbstractActualCompactUnitSecondCountable
import HomogeneousRanders.AbstractActualContactWedgeProbability
import HomogeneousRanders.ActualLiouvilleTraceAveraging
import HomogeneousRanders.AbstractActualCurvatureVelocityScale

/-! The original average trace criterion on an arbitrary compact
smooth Finsler atlas, with genuine unit flow and actual contact
probability. The geometric proof does not require a sphere or
homogeneity. A common endpoint and no earlier conjugate point
supply the boundary conditions of the exact index argument. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff BigOperators Interval ENNReal
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
local notation "U" => AbstractManifoldUnitState A
local instance : MeasurableSpace U := borel U
local instance : BorelSpace U := ⟨rfl⟩

theorem abstractActualCompactAtlasComplete [CompactSpace M] (hn : 1≤n) :
    Nonempty (AbstractActualCompleteFlow (AbstractAtlasGeo A)) := by
  letI : CompactSpace U := abstractActualCompactUnitBundle A hn
  exact abstractHomogeneousTwoSidedComplete (univ:Set U) isCompact_univ (AbstractAtlasGeo A)
    (abstractAtlasGeoRestrict A) (fun x _=>abstractAtlasActualLocalExistence A x)
    (fun y=>⟨y,mem_univ y,Equiv.refl U,rfl,fun d c hc=>by simpa using hc⟩)
    (abstractAtlasGeoTranslate A) (abstractAtlasGeoUnique A) (abstractAtlasGeoCongr A)

variable (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))

theorem abstractActualUnitFlowJointContinuous :
    Continuous (fun p : U×ℝ=>G.flow p.2 p.1) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨i,hi⟩ := A.cover (abstractUnitStateBase A p.1)
  obtain ⟨j,hj⟩ := A.cover (abstractUnitStateBase A (G.flow p.2 p.1))
  obtain ⟨F,hF,hEq⟩ := abstractActualJointTimeChartSmooth A G p.2 p.1 i j hi hj
  let B := fun p : U×ℝ=>F (abstractStatePhaseCoordinates A i p.1,p.2)
  have hPhase : ContinuousAt (fun r : U×ℝ => (abstractStatePhaseCoordinates A i r.1,r.2)) p :=
    ((abstractStatePhaseCoordinatesContinuousAt A i p.1 hi).comp continuous_fst.continuousAt).prodMk continuous_snd.continuousAt
  have hB : ContinuousAt B p := by
    change ContinuousAt (F ∘ (fun r : U×ℝ => (abstractStatePhaseCoordinates A i r.1,r.2))) p
    exact ContinuousAt.comp (f := fun r : U×ℝ => (abstractStatePhaseCoordinates A i r.1,r.2))
      (g := F) (x := p) hF.continuousAt hPhase
  let W := {p : U×ℝ|abstractUnitStateBase A (G.flow p.2 p.1)∈(A.chart j).source ∧
      abstractStatePhaseCoordinates A j (G.flow p.2 p.1)=B p}
  have hpW : p∈W := hEq.self_of_nhds
  let H : W→AbstractTangentChartDomain A j := fun p=>
    (⟨(B p.val).1,by rw [←p.property.2];exact (A.chart j).map_source p.property.1⟩,(B p.val).2)
  have hH : ContinuousAt H ⟨p,hpW⟩ := by
    have h : ContinuousAt (fun r : W => B r.val) ⟨p,hpW⟩ :=
      ContinuousAt.comp (f := (Subtype.val : W → U×ℝ)) (g := B) (x := ⟨p,hpW⟩)
        hB continuous_subtype_val.continuousAt
    have h1 : ContinuousAt (fun r : W => (H r).1) ⟨p,hpW⟩ := by
      apply IsInducing.subtypeVal.continuousAt_iff.mpr
      exact ContinuousAt.comp (f := fun r : W => B r.val) (g := Prod.fst) (x := ⟨p,hpW⟩)
        continuous_fst.continuousAt h
    have h2 : ContinuousAt (fun r : W => (H r).2) ⟨p,hpW⟩ :=
      ContinuousAt.comp (f := fun r : W => B r.val) (g := Prod.snd) (x := ⟨p,hpW⟩)
        continuous_snd.continuousAt h
    exact h1.prodMk h2
  have hMap (p : W) : abstractTangentChartMap A j (H p)=(G.flow p.val.2 p.val.1).val := by
    apply abstractActualTangentCoordinateUnique A j
    · change (A.chart j).symm (B p.val).1=abstractUnitStateBase A (G.flow p.val.2 p.val.1)
      rw [←p.property.2]
      exact (A.chart j).left_inv p.property.1
    · exact (A.chart j).map_target (H p).1.property
    · rw [abstractTangentCoordinateVelocitySame]
      exact (congrArg Prod.snd p.property.2).symm
  have hc : ContinuousAt (fun p : W=> (⟨abstractTangentChartMap A j (H p),by
      rw [hMap];exact (G.flow p.val.2 p.val.1).property⟩ : U)) ⟨p,hpW⟩ := by
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    exact (abstractTangentChartMapContinuous A j).continuousAt.comp hH
  have he : W.restrict (fun p : U×ℝ=>G.flow p.2 p.1)=(fun p : W=>⟨abstractTangentChartMap A j (H p),
      by rw [hMap];exact (G.flow p.val.2 p.val.1).property⟩) := by
    funext p
    exact Subtype.ext (hMap p).symm
  have hW : W ∈ nhds p := hEq
  apply ContinuousWithinAt.continuousAt _ hW
  apply (continuousWithinAt_iff_continuousAt_restrict (fun p : U×ℝ => G.flow p.2 p.1) hpW).mpr
  rw [he]
  exact hc

theorem abstractActualUnitFlagToConstant
    (fallback : U)
    (hUnit : ∀ z : U,∀ i,abstractUnitStateBase A z∈(A.chart i).source→
      FlagEquation (abstractAtlasEnergy A i) (abstractStatePosition A i z) (abstractStateVelocity A i z) 1) :
    AbstractAtlasConstantFlag A 1 := by
  intro i q v hq hv
  let r := A.norm i q v
  have hr : 0<r := A.normPositive i q v hq hv
  let u := r⁻¹ • v
  let z := abstractActualVariableNormalizedState A i fallback (q,v)
  have hreg := abstractActualVariableNormalizedStateCoordinate A i fallback (q,v) ⟨hq,hv⟩
  have hSrc : abstractUnitStateBase A z∈(A.chart i).source := by
    rw [hreg.1];exact (A.chart i).map_target hq
  have hQ : abstractStatePosition A i z=q := congrArg Prod.fst hreg.2
  have hV : abstractStateVelocity A i z=u := congrArg Prod.snd hreg.2
  have hu : u≠0 := smul_ne_zero (inv_ne_zero hr.ne') hv
  have hv' : r • u=v := by unfold u;rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have h := hUnit z i hSrc
  rw [hQ,hV] at h
  intro w hw
  rw [←hv',abstractAtlasGScale A i q u hq hu r hr,bilinearSmulFirst] at hw
  have hnormal := (mul_eq_zero.mp hw).resolve_left hr.ne'
  have h0 := h w hnormal
  rw [←hv',abstractAtlasGScale A i q u hq hu r hr,abstractActualCurvatureVelocityScale A i q u hq hu r hr,
    abstractAtlasEnergyScale A i q u hq r hr,matrixActSmulActual,bilinearSmulFirst,h0]
  ring

include G in
theorem abstractActualConstantFlagUnitRicci (hn : 2≤n) (hK : AbstractAtlasConstantFlag A 1)
    (z : U) : abstractActualStateRicci A z=((n-1:ℕ):ℝ) := by
  obtain ⟨i,hi⟩ := A.cover (abstractUnitStateBase A z)
  let q := fun r=>abstractStatePosition A i (G.flow r z)
  let v := fun r=>abstractStateVelocity A i (G.flow r z)
  have h0 : G.flow 0 z=z := G.initial _
  have hi0 : abstractUnitStateBase A (G.flow 0 z)∈(A.chart i).source := by rwa [h0]
  obtain ⟨hqt,hvt⟩ := abstractUnitStateSlit A i (G.flow 0 z) hi0
  obtain ⟨hq,hv⟩ := (abstractAtlasCompleteFlowGlobalGeodesic A G z 0).2 i hi0
  have hNormal := abstractAtlasNormalCurvature A i q v 0 hqt hvt hq hv
    (abstractAtlasUnitCoordinateNorm A i (G.flow 0 z) hi0) 1 hK
  have hRad := abstractAtlasRadialCurvatureAlongGeodesic A i q v 0 hqt hvt hq hv
  have htrace := scalarNormalTrace (gMatrix (abstractAtlasEnergy A i) (q 0) (v 0))
    (curvatureMatrix (abstractAtlasEnergy A i) (q 0) (v 0)) (v 0) 1
    (A.strongConvex i (q 0) (v 0) (v 0) hqt hvt hvt).ne' hRad hNormal
  rw [abstractActualStateRicciRegistration A G z i hi,←h0]
  unfold RicciTrace
  rw [htrace,Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
  ring

theorem abstractActualLiouvilleTraceCriterion [CompactSpace M]
    (hn : 2≤n) (fallback : U)
    (hEnd : ∀ y z : U,abstractUnitStateBase A y=abstractUnitStateBase A z→
      abstractUnitStateBase A (G.flow Real.pi y)=abstractUnitStateBase A (G.flow Real.pi z))
    (hNC : ∀ z t,0<t→t<Real.pi→¬AbstractAtlasConjugateAt A (fun r=>G.flow r z) t) :
    ∃ C : AbstractContactFiniteCharts A, let μ := abstractActualContactProbability A C fallback
    μ univ=1 ∧
      (∀ V : Set U,IsOpen V→V.Nonempty→μ V≠0) ∧
      (∀ t,MeasurePreserving (G.flow t) μ μ) ∧
      (∫ z,abstractActualStateRicci A z ∂μ)≤((n-1:ℕ):ℝ) ∧
      ((∫ z,abstractActualStateRicci A z ∂μ)=((n-1:ℕ):ℝ)↔AbstractAtlasConstantFlag A 1) := by
  letI : CompactSpace U := abstractActualCompactUnitBundle A (by omega)
  letI : T2Space U := abstractActualUnitBundleHausdorff A
  letI : SecondCountableTopology U := abstractActualCompactUnitBundleSecondCountable A (by omega)
  letI : FirstCountableTopology U := abstractActualCompactUnitBundleFirstCountable A (by omega)
  obtain ⟨C⟩ := abstractContactFiniteChartsExists A
  let μ := abstractActualContactProbability A C fallback
  obtain ⟨hμ,hfull,hp,hInt⟩ := abstractActualContactProbabilityProperties A C fallback G hn
  have hh : Continuous (fun p : ℝ×U=>G.flow p.1 p.2) :=
    (abstractActualUnitFlowJointContinuous A G).comp (continuous_snd.prodMk continuous_fst)
  have hIndex : ∀ z,0≤∫ t in 0..Real.pi,((n-1:ℕ):ℝ)*Real.cos t^2-abstractActualStateRicci A (G.flow t z)*Real.sin t^2 :=
    fun z=>(abstractActualGeodesicTraceIndex A G z hn (fun y hy=>hEnd y z hy) (hNC z)).1
  have hA := continuousInvariantTraceAverage G.flow hh (abstractActualStateRicci A)
    (abstractActualStateRicciContinuous A G) μ hμ hfull hp ((n-1:ℕ):ℝ) hIndex
  refine ⟨C,hμ,hfull,hp,hA.1,⟨?_,?_⟩⟩
  · intro he
    apply abstractActualUnitFlagToConstant A fallback
    intro z i hi
    let t := Real.pi/2
    let y := G.flow (-t) z
    have hY : G.flow t y=z := by unfold y;rw [←G.groupLaw,add_neg_cancel,G.initial]
    have h := (abstractActualGeodesicTraceIndex A G y hn (fun w hw=>hEnd w y hw) (hNC y)).2
      (hA.2 he y) t ⟨by dsimp [t];linarith [Real.pi_pos],by dsimp [t];linarith [Real.pi_pos]⟩ i
      (by change abstractUnitStateBase A (G.flow t y)∈(A.chart i).source; rwa [hY])
    change FlagEquation (abstractAtlasEnergy A i) (abstractStatePosition A i (G.flow t y))
      (abstractStateVelocity A i (G.flow t y)) 1 at h
    rwa [hY] at h
  · intro h
    have he : abstractActualStateRicci A=(fun _ : U=>((n-1:ℕ):ℝ)) :=
      funext (abstractActualConstantFlagUnitRicci A G hn h)
    rw [he,integral_const,measureReal_def,hμ]
    simp

end
end HomogeneousRanders
