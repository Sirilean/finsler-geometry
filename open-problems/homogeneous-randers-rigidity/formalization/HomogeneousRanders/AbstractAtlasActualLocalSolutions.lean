import HomogeneousRanders.AbstractAtlasLocalFlow

/-! The local coordinate Picard solutions project to actual curves
of the unit tangent quotient. Cross-chart covariance proves the
original atlas equation in every chart, so these are honest
local geodesics on the general manifold. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)

def abstractPhaseUnitState (i : I) (z : AbstractChartPhase n)
    (hz : z∈abstractChartSlit A i) (hu : A.norm i z.1 z.2=1) :
    AbstractManifoldUnitState A :=
  ⟨abstractTangentChartMap A i (⟨z.1,hz.1⟩,z.2),hu⟩

theorem abstractPhaseUnitStateBase (i : I) (z : AbstractChartPhase n)
    (hz : z∈abstractChartSlit A i) (hu : A.norm i z.1 z.2=1) :
    abstractUnitStateBase A (abstractPhaseUnitState A i z hz hu)=(A.chart i).symm z.1 := rfl

theorem abstractPhaseUnitStateCoordinates (i j : I) (z : AbstractChartPhase n)
    (hz : z∈abstractChartSlit A i) (hu : A.norm i z.1 z.2=1)
    (hj : (A.chart i).symm z.1∈(A.chart j).source) :
    abstractStatePosition A j (abstractPhaseUnitState A i z hz hu)=abstractChartTransition A i j z.1 ∧
    abstractStateVelocity A j (abstractPhaseUnitState A i z hz hu)=
      fderiv ℝ (abstractChartTransition A i j) z.1 z.2 :=
  ⟨rfl,abstractTangentCoordinateVelocityMk A j i (⟨z.1,hz.1⟩,z.2) hj⟩

section LocalCurve
variable (i : I) (ε : ℝ) (hε : 0<ε)
  (z : ℝ→AbstractChartPhase n)
  (hD : ∀ t∈Icc (-ε) ε,HasDerivAt z (abstractChartPhaseField A i (z t)) t)
  (hS : ∀ t∈Icc (-ε) ε,z t∈abstractChartSlit A i)
  (hunit : A.norm i (z 0).1 (z 0).2=1)

def abstractActualLocalChartCurve (t : ℝ) : AbstractManifoldUnitState A :=
  if ht : t∈Icc (-ε) ε then
    abstractPhaseUnitState A i (z t) (hS t ht)
      (abstractChartLocalODEUnit A i ε hε z hD hS hunit t ht)
  else abstractPhaseUnitState A i (z 0) (hS 0 (by constructor <;> linarith)) hunit

theorem abstractActualLocalChartCurveAt (t : ℝ) (ht : t∈Icc (-ε) ε) :
    abstractActualLocalChartCurve A i ε hε z hD hS hunit t=
      abstractPhaseUnitState A i (z t) (hS t ht)
        (abstractChartLocalODEUnit A i ε hε z hD hS hunit t ht) := by
  simp [abstractActualLocalChartCurve,ht]

theorem abstractActualLocalChartCurveContinuous :
    ContinuousOn (abstractActualLocalChartCurve A i ε hε z hD hS hunit) (Icc (-ε) ε) := by
  let J := Icc (-ε) ε
  have hz : ContinuousOn z J := fun t ht=>(hD t ht).continuousAt.continuousWithinAt
  have hZ : Continuous (fun t : J=>z t.val) := continuousOn_iff_continuous_restrict.mp hz
  let c : J→AbstractTangentChartDomain A i := fun t=> (⟨(z t.val).1,(hS t.val t.property).1⟩,(z t.val).2)
  have hc : Continuous c :=
    ((continuous_fst.comp hZ).subtype_mk _).prodMk (continuous_snd.comp hZ)
  have hP : Continuous (fun t : J=>
      (⟨abstractTangentChartMap A i (c t),abstractChartLocalODEUnit A i ε hε z hD hS hunit t.val t.property⟩ :
        AbstractManifoldUnitState A)) :=
    ((abstractTangentChartMapContinuous A i).comp hc).subtype_mk _
  apply continuousOn_iff_continuous_restrict.mpr
  convert hP using 1
  funext t
  exact abstractActualLocalChartCurveAt A i ε hε z hD hS hunit t.val t.property

theorem abstractActualLocalChartCurveGeo :
    AbstractAtlasGeo A ε (abstractActualLocalChartCurve A i ε hε z hD hS hunit) := by
  let c := abstractActualLocalChartCurve A i ε hε z hD hS hunit
  intro t ht
  have htc : t∈Icc (-ε) ε := Ioo_subset_Icc_self ht
  refine ⟨(abstractActualLocalChartCurveContinuous A i ε hε z hD hS hunit t htc).continuousAt
    (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self),?_⟩
  intro j hj
  have hct := abstractActualLocalChartCurveAt A i ε hε z hD hS hunit t htc
  have hj' : (A.chart i).symm (z t).1∈(A.chart j).source := by
    rwa [hct,abstractPhaseUnitStateBase] at hj
  let q := fun s=>(z s).1
  let w := fun s=>(z s).2
  let a := abstractChartTransition A i j
  let Q := fun s=>a (q s)
  let V := fun s=>fderiv ℝ a (q s) (w s)
  have hqd : HasDerivAt q (w t) t := (hD t htc).fst
  have hwd : HasDerivAt w ((-2:ℝ) • spray (abstractAtlasEnergy A i) (q t) (w t)) t := (hD t htc).snd
  have h := abstractCrossChartPreservesSpray A i j q w t (hS t htc).1 (hS t htc).2 hj' hqd hwd
  have hnear : ∀ᶠ s in nhds t,s∈Icc (-ε) ε ∧ (A.chart i).symm (q s)∈(A.chart j).source := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2,
      hqd.continuousAt.tendsto.eventually (abstractChartTransitionNear A i j (q t) (hS t htc).1 hj')] with s hs hs'
    exact ⟨Ioo_subset_Icc_self hs,hs'.2⟩
  have hpos : (fun s=>abstractStatePosition A j (c s))=ᶠ[nhds t] Q := by
    filter_upwards [hnear] with s hs
    change abstractStatePosition A j (c s)=a (q s)
    unfold c
    rw [abstractActualLocalChartCurveAt A i ε hε z hD hS hunit s hs.1]
    exact (abstractPhaseUnitStateCoordinates A i j (z s) (hS s hs.1) _ hs.2).1
  have hvel : (fun s=>abstractStateVelocity A j (c s))=ᶠ[nhds t] V := by
    filter_upwards [hnear] with s hs
    change abstractStateVelocity A j (c s)=fderiv ℝ a (q s) (w s)
    unfold c
    rw [abstractActualLocalChartCurveAt A i ε hε z hD hS hunit s hs.1]
    exact (abstractPhaseUnitStateCoordinates A i j (z s) (hS s hs.1) _ hs.2).2
  have hp := h.1.congr_of_eventuallyEq hpos
  have hv := h.2.congr_of_eventuallyEq hvel
  change HasDerivAt _ ((-2:ℝ) • spray (abstractAtlasEnergy A j) (Q t) (V t)) t at hv
  rw [←hpos.eq_of_nhds,←hvel.eq_of_nhds] at hv
  change HasDerivAt _ (V t) t at hp
  rw [←hvel.eq_of_nhds] at hp
  exact ⟨hp,hv⟩

end LocalCurve

theorem abstractAtlasActualLocalExistence (x : AbstractManifoldUnitState A) :
    ∃ U : Set (AbstractManifoldUnitState A),IsOpen U ∧ x∈U ∧
      ∃ d : ℝ,0<d ∧ ∀ y∈U,∃ c : ℝ→AbstractManifoldUnitState A,c 0=y ∧ AbstractAtlasGeo A d c := by
  obtain ⟨w,hw⟩ := Quotient.exists_rep x.val
  let i := w.1
  let p : AbstractChartPhase n := (w.2.1.val,w.2.2)
  have hunit : A.norm i p.1 p.2=1 := by
    have h := x.property
    rw [←hw] at h
    exact h
  have hp : p∈abstractChartSlit A i := ⟨w.2.1.property,fun h=>by
    rw [h,A.normZero i p.1 w.2.1.property] at hunit
    norm_num at hunit⟩
  obtain ⟨r,hr,ε,hε,flow,h0,hD,hS⟩ := abstractChartLocalPicard A i p hp
  let W : Set (AbstractTangentChartDomain A i) :=
    {w | (w.1.val,w.2)∈Metric.ball p r}
  have hWo : IsOpen W := Metric.isOpen_ball.preimage
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  let U : Set (AbstractManifoldUnitState A) :=
    Subtype.val ⁻¹' (abstractTangentChartMap A i '' W)
  have hU : IsOpen U := ((abstractTangentChartMapOpen A i) W hWo).preimage continuous_subtype_val
  have hx : x∈U := ⟨w.2,Metric.mem_ball_self hr,hw⟩
  refine ⟨U,hU,hx,ε,hε,?_⟩
  intro y hy
  obtain ⟨w',hw',hy'⟩ := hy
  let p' : AbstractChartPhase n := (w'.1.val,w'.2)
  have hyunit : A.norm i p'.1 p'.2=1 := by
    have h := y.property
    rw [←hy'] at h
    exact h
  let c := abstractActualLocalChartCurve A i ε hε (flow p') (hD p' hw') (hS p' hw')
    (by rw [h0 p' hw'];exact hyunit)
  refine ⟨c,?_,abstractActualLocalChartCurveGeo A i ε hε _ (hD p' hw') (hS p' hw') _⟩
  apply Subtype.ext
  unfold c
  rw [abstractActualLocalChartCurveAt A i ε hε _ (hD p' hw') (hS p' hw') _ 0
    (by constructor <;> linarith)]
  change abstractTangentChartMap A i (⟨(flow p' 0).1,_⟩,(flow p' 0).2)=y.val
  have hEq := h0 p' hw'
  have hPair : (⟨(flow p' 0).1,(hS p' hw' 0 (by constructor <;> linarith)).1⟩,
      (flow p' 0).2)=w' := by
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst hEq)
    · exact congrArg (fun z : AbstractChartPhase n => z.2) hEq
  rw [hPair,hy']

end
end HomogeneousRanders
