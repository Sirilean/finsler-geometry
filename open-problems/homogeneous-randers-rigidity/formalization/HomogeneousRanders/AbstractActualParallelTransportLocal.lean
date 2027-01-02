import HomogeneousRanders.AbstractActualAngularJacobiWithEndpoints
import HomogeneousRanders.AbstractScalarCrossChartConnection
import HomogeneousRanders.ActualLinearVariationalUniqueness
import HomogeneousRanders.ODEFlowC1Dependence

/-! Genuine parallel transport along an actual general-atlas geodesic.
The local connection is the literal velocity derivative of its
canonical spray; its overlap law is already proved from the spray.
No global frame or parallel transport is assumed. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
  (z : AbstractManifoldUnitState A)
local notation "γ" => (fun r=>G.flow r z)
local notation "x" => (fun r=>abstractUnitStateBase A (G.flow r z))
local notation "q" => (fun i r=>abstractStatePosition A i (G.flow r z))
local notation "v" => (fun i r=>abstractStateVelocity A i (G.flow r z))

def abstractActualParallelCoefficient (i : I) (t : ℝ) : Vec (Fin n)→L[ℝ]Vec (Fin n) :=
  -fderiv ℝ (spray (abstractAtlasEnergy A i) (q i t)) (v i t)

def AbstractActualParallelFieldOn (J : ℝ→AbstractManifoldTangent A) (U : Set ℝ) : Prop :=
  (∀ t,abstractTangentBase A (J t)=x t) ∧
  ∀ t∈U,∀ i,x t∈(A.chart i).source→
    HasDerivWithinAt (fun r=>abstractTangentCoordinateVelocity A i (J r))
      (abstractActualParallelCoefficient A G z i t (abstractTangentCoordinateVelocity A i (J t))) U t

theorem abstractActualParallelCoefficientContinuousAt (i : I) (t : ℝ)
    (hi : x t∈(A.chart i).source) :
    ContinuousAt (abstractActualParallelCoefficient A G z i) t := by
  let p := fun t=>abstractStatePhaseCoordinates A i (G.flow t z)
  let f := fun a : AbstractChartPhase n=>fderiv ℝ (spray (abstractAtlasEnergy A i) a.1) a.2
  obtain ⟨hq,hv⟩ := abstractUnitStateSlit A i (G.flow t z) hi
  have hs := abstractAtlasSpraySmooth A i (q i t) (v i t) hq hv
  have hF : ContDiffAt ℝ ∞ f (p t) := by
    let h := fun b : AbstractChartPhase n×Vec (Fin n)=>spray (abstractAtlasEnergy A i) b.1.1 b.2
    have hm : ContDiffAt ℝ ∞ (fun b : AbstractChartPhase n×Vec (Fin n)=>(b.1.1,b.2))
        ((q i t,v i t),v i t) := by fun_prop
    have hH : ContDiffAt ℝ ∞ h ((q i t,v i t),v i t) := by
      change ContDiffAt ℝ ∞
        (fun b : AbstractChartPhase n×Vec (Fin n)=>
          Function.uncurry (spray (abstractAtlasEnergy A i)) (b.1.1,b.2))
        ((q i t,v i t),v i t)
      exact ContDiffAt.fun_comp (f:=fun b : AbstractChartPhase n×Vec (Fin n)=>(b.1.1,b.2))
        (g:=Function.uncurry (spray (abstractAtlasEnergy A i)))
        ((q i t,v i t),v i t) hs hm
    exact hH.fderiv contDiffAt_snd (by simp)
  have hp : ContinuousAt p t := ContinuousAt.comp
    (f:=fun r : ℝ=>G.flow r z) (g:=abstractStatePhaseCoordinates A i)
    (abstractStatePhaseCoordinatesContinuousAt A i (G.flow t z) hi)
    (abstractAtlasCompleteFlowContinuous A G z).continuousAt
  exact (hF.continuousAt.comp hp).neg

theorem abstractActualTangentCoordinateUnique (i : I) (a b : AbstractManifoldTangent A)
    (hBase : abstractTangentBase A a=abstractTangentBase A b)
    (ha : abstractTangentBase A a∈(A.chart i).source)
    (hVel : abstractTangentCoordinateVelocity A i a=abstractTangentCoordinateVelocity A i b) :
    a=b := by
  have ha' : a∈range (abstractTangentChartMap A i) := by rw [abstractTangentChartRange];exact ha
  have hb' : b∈range (abstractTangentChartMap A i) := by
    rw [abstractTangentChartRange]
    change abstractTangentBase A b∈(A.chart i).source
    rwa [←hBase]
  obtain ⟨p,rfl⟩ := ha'
  obtain ⟨r,rfl⟩ := hb'
  apply congrArg (abstractTangentChartMap A i)
  apply Prod.ext
  · apply Subtype.ext
    change (A.chart i).symm p.1.val=(A.chart i).symm r.1.val at hBase
    exact (A.chart i).symm.injOn p.1.property r.1.property hBase
  · simpa only [abstractTangentCoordinateVelocitySame] using hVel

theorem abstractActualParallelLocal
    (i : I) (a b : ℝ) (hab : a≤b)
    (hChart : ∀ t∈Icc a b,x t∈(A.chart i).source)
    (w₀ : AbstractManifoldTangent A) (hw₀ : abstractTangentBase A w₀=x a) :
    ∃ J : ℝ→AbstractManifoldTangent A, J a=w₀ ∧ AbstractActualParallelFieldOn A G z J (Icc a b) := by
  classical
  let C := abstractActualParallelCoefficient A G z i
  let clamp := fun t : ℝ=>max a (min b t)
  have hclamp (t : ℝ) : clamp t∈Icc a b := ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩
  have hclampId (t : ℝ) (ht : t∈Icc a b) : clamp t=t := by unfold clamp;rw [min_eq_right ht.2,max_eq_right ht.1]
  have hC : ContinuousOn C (Icc a b) := fun t ht=>(abstractActualParallelCoefficientContinuousAt A G z i t (hChart t ht)).continuousWithinAt
  have hClamp : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hCc : Continuous (fun t=>C (clamp (a+t))) :=
    hC.comp_continuous
      (show Continuous (fun t : ℝ=>clamp (a+t)) from hClamp.comp (continuous_const.add continuous_id))
      (fun t=>hclamp (a+t))
  obtain ⟨u,hu0,hu⟩ := actualLinearODEOnFiniteWindow (fun t=>C (clamp (a+t))) (b-a)
    (sub_nonneg.mpr hab) hCc.continuousOn (abstractTangentCoordinateVelocity A i w₀)
  let U := fun t=>u (t-a)
  have hU (t : ℝ) (ht : t∈Icc a b) : HasDerivAt U (C t (U t)) t := by
    have hh := hu (t-a) ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩
    have hShift : HasDerivAt (fun r : ℝ=>r-a) 1 t := (hasDerivAt_id t).sub_const a
    have hd := hh.scomp t hShift
    simpa [U,show a+(t-a)=t by ring,hclampId t ht] using hd
  let J := fun t=>if h : x t∈(A.chart i).source then
    abstractTangentChartMap A i (⟨q i t,(A.chart i).map_source h⟩,U t)
    else (G.flow t z).val
  have hBase : ∀ t,abstractTangentBase A (J t)=x t := by
    intro t
    unfold J
    split_ifs with ht
    · change (A.chart i).symm (q i t)=x t
      exact (A.chart i).left_inv ht
    · rfl
  have hCoord (t : ℝ) (ht : x t∈(A.chart i).source) : abstractTangentCoordinateVelocity A i (J t)=U t := by
    unfold J
    rw [dif_pos ht,abstractTangentCoordinateVelocitySame]
  have hJa : J a=w₀ := by
    have ha := hChart a ⟨le_rfl,hab⟩
    apply abstractActualTangentCoordinateUnique A i (J a) w₀ ((hBase a).trans hw₀.symm) (by rw [hBase a];exact ha)
    rw [hCoord a ha]
    simpa [U] using hu0
  refine ⟨J,hJa,hBase,?_⟩
  intro t ht j hj
  have hi := hChart t ht
  have hq := (abstractAtlasCompleteFlowGlobalGeodesic A G z t).2 i hi |>.1
  have hqt := (abstractUnitStateSlit A i (G.flow t z) hi).1
  have hvt := (abstractUnitStateSlit A i (G.flow t z) hi).2
  have hj' : (A.chart i).symm (q i t)∈(A.chart j).source := by
    change (A.chart i).symm (A.chart i (x t))∈_
    rw [(A.chart i).left_inv hi];exact hj
  let D := fun r=>fderiv ℝ (abstractChartTransition A i j) (q i r)
  have hD0 := ((A.transitionSmooth i j (q i t) hqt hj').fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have hD : HasDerivAt D
      ((fderiv ℝ (fderiv ℝ (abstractChartTransition A i j)) (q i t)) (v i t)) t :=
    hD0.hasFDerivAt.comp_hasDerivAt t hq
  have hU' := hD.clm_apply (hU t ht)
  have hNear : ∀ᶠ r in nhds t,x r∈(A.chart i).source ∧ x r∈(A.chart j).source := by
    have hc := (abstractUnitStateBaseContinuous A).comp (abstractAtlasCompleteFlowContinuous A G z)
    filter_upwards [hc.continuousAt.eventually ((A.chart i).open_source.mem_nhds hi),
      hc.continuousAt.eventually ((A.chart j).open_source.mem_nhds hj)] with r hr hs
    exact ⟨hr,hs⟩
  have he : (fun r=>abstractTangentCoordinateVelocity A j (J r))=ᶠ[nhds t](fun r=>D r (U r)) := by
    filter_upwards [hNear] with r hr
    rw [abstractTangentCoordinateTransition A (J r) i j
      (by rw [hBase r];exact hr.1) (by rw [hBase r];exact hr.2),
      hBase r,hCoord r hr.1]
    rfl
  have hConn := abstractCrossChartConnectionPointwise A i j (q i t) (v i t) (U t) hqt hvt hj'
  have hPhase := abstractStatePhaseTransition A i j (G.flow t z) hi hj
  have hQ : q j t=abstractChartTransition A i j (q i t) := congrArg Prod.fst hPhase
  have hV : v j t=D t (v i t) := congrArg Prod.snd hPhase
  have hJt : abstractTangentCoordinateVelocity A j (J t)=D t (U t) := he.eq_of_nhds
  apply (hU'.congr_of_eventuallyEq he).hasDerivWithinAt.congr_deriv
  unfold abstractActualParallelCoefficient C
  rw [hQ,hV,hJt]
  change ((fderiv ℝ (fderiv ℝ (abstractChartTransition A i j)) (q i t)) (v i t)) (U t)+
    fderiv ℝ (abstractChartTransition A i j) (q i t)
      (-(fderiv ℝ (spray (abstractAtlasEnergy A i) (q i t)) (v i t) (U t))) =
      -(fderiv ℝ (spray (abstractAtlasEnergy A j) (abstractChartTransition A i j (q i t)))
        (fderiv ℝ (abstractChartTransition A i j) (q i t) (v i t))
        (fderiv ℝ (abstractChartTransition A i j) (q i t) (U t)))
  dsimp only at hConn
  rw [map_neg,←hConn]
  abel

end
end HomogeneousRanders
