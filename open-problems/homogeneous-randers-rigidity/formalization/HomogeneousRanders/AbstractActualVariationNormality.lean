import HomogeneousRanders.AbstractAtlasVariationTangent
import HomogeneousRanders.ActualIsometryVariation

/-! Differentiating the invariant unit energy with respect to the
actual initial parameter, and using the actual Euler--Lagrange
equation in each chart, proves a conserved global pairing of the
geodesic velocity and its variation. Fixed-base variations are
therefore globally normal. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff BigOperators
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
  (c : ℝ→AbstractManifoldUnitState A)

theorem abstractAtlasEnergyHessianEuler (i : I) (q v w : Vec (Fin n))
    (hq : q∈(A.chart i).target) (hv : v≠0) :
    bilinear (gMatrix (abstractAtlasEnergy A i) q v) v w=
      localMomentum (abstractAtlasEnergy A i) q v w := by
  let L := abstractAtlasEnergy A i
  have h := abstractAtlasMomentumVelocityDerivative A i q v w v hq hv
  have he : (fun s : ℝ=>localMomentum L q (v+s • v) w)=ᶠ[nhds 0]
      (fun s=>(1+s)*localMomentum L q v w) := by
    filter_upwards [lt_mem_nhds (by norm_num : (-1:ℝ)<0)] with s hs
    rw [show v+s • v=(1+s) • v by rw [add_smul,one_smul]]
    rw [derivativeCoordinateExpansion,derivativeCoordinateExpansion,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    change w k*dY L q ((1+s) • v) k=(1+s)*(w k*dY L q v k)
    rw [abstractAtlasDYScale A i q v hq hv (1+s) (by linarith)]
    ring
  have hd := (((hasDerivAt_id (0:ℝ)).const_add 1).mul_const (localMomentum L q v w))
  have h' := h.unique (by simpa using hd.congr_of_eventuallyEq he)
  rw [bilinearSymmetric _ (abstractAtlasMetricSymmetric A i q v hq hv)]
  exact h'

theorem abstractActualInitialEnergyVariationZero
    (hc : AbstractSmoothInitialFamily A c) (i : I) (t : ℝ)
    (hi : abstractUnitStateBase A (G.flow t (c 0))∈(A.chart i).source) :
    let q := abstractStatePosition A i (G.flow t (c 0))
    let v := abstractStateVelocity A i (G.flow t (c 0))
    let j := fun r=>abstractTangentCoordinateVelocity A i (abstractActualInitialJacobi A G c r)
    let L := abstractAtlasEnergy A i
    (∑ k,dX L q v k*j t k)+(∑ k,dY L q v k*deriv j t k)=0 := by
  let d := fun s=>G.flow t (c s)
  let q := abstractStatePosition A i (d 0)
  let v := abstractStateVelocity A i (d 0)
  let j := fun r=>abstractTangentCoordinateVelocity A i (abstractActualInitialJacobi A G c r)
  let L := abstractAtlasEnergy A i
  have h1 : HasDerivAt (abstractStatePosition A i ∘ d) (abstractActualInitialVariationPhase A G c i t).1 0 := (abstractActualInitialVariationHasDerivAt A G c hc i t hi).fst
  have h2 : HasDerivAt (abstractStateVelocity A i ∘ d) (abstractActualInitialVariationPhase A G c i t).2 0 := (abstractActualInitialVariationHasDerivAt A G c hc i t hi).snd
  rw [←abstractActualInitialJacobiCoordinate A G c hc i t hi] at h1
  rw [←(abstractActualInitialJacobiChartRates A G c hc i t hi).1.deriv] at h2
  have hnear := ((abstractUnitStateBaseContinuous A).continuousAt.comp
    (abstractActualInitialFamilyAtTime A G c hc t).1).eventually ((A.chart i).open_source.mem_nhds hi)
  have hInv : (fun s=>L (abstractStatePosition A i (d s)) (abstractStateVelocity A i (d s)))=ᶠ[nhds 0]
      (fun _=>L q v) := by
    filter_upwards [hnear] with s hs
    change (A.norm i (abstractStatePosition A i (d s)) (abstractStateVelocity A i (d s)))^2/2=
      (A.norm i q v)^2/2
    rw [abstractAtlasUnitCoordinateNorm A i (d s) hs,abstractAtlasUnitCoordinateNorm A i (d 0) hi]
  exact actualLocalEnergyInvariantDerivative L (abstractStatePosition A i ∘ d)
    (abstractStateVelocity A i ∘ d) q v (j t) (deriv j t) rfl rfl h1 h2
    ((abstractAtlasEnergySmooth A i q v (abstractUnitStateSlit A i (d 0) hi).1
      (abstractUnitStateSlit A i (d 0) hi).2).differentiableAt (by simp)) hInv

def abstractActualVariationMomentum (t : ℝ) : ℝ :=
  let y := G.flow t (c 0)
  abstractAtlasGram A y y.val (abstractActualInitialJacobi A G c t)

theorem abstractActualVariationMomentumChart (i : I) (t : ℝ)
    (hi : abstractUnitStateBase A (G.flow t (c 0))∈(A.chart i).source) :
    abstractActualVariationMomentum A G c t=
      ∑ k,dY (abstractAtlasEnergy A i) (abstractStatePosition A i (G.flow t (c 0)))
        (abstractStateVelocity A i (G.flow t (c 0))) k*
        abstractTangentCoordinateVelocity A i (abstractActualInitialJacobi A G c t) k := by
  unfold abstractActualVariationMomentum
  rw [abstractAtlasGramInChart A i _ _ _ rfl (abstractActualInitialJacobiBase A G c t) hi]
  unfold abstractAtlasChartGram
  change bilinear (gMatrix (abstractAtlasEnergy A i) _ _)
    (abstractStateVelocity A i (G.flow t (c 0))) _=_
  rw [abstractAtlasEnergyHessianEuler A i _ _ _
    (abstractUnitStateSlit A i (G.flow t (c 0)) hi).1 (abstractUnitStateSlit A i (G.flow t (c 0)) hi).2]
  rw [derivativeCoordinateExpansion]
  exact Finset.sum_congr rfl (fun k _=>mul_comm _ _)

theorem abstractActualVariationMomentumConstant
    (hc : AbstractSmoothInitialFamily A c) (t : ℝ) :
    abstractActualVariationMomentum A G c t=abstractActualVariationMomentum A G c 0 := by
  have hD : ∀ r,HasDerivAt (abstractActualVariationMomentum A G c) 0 r := by
    intro r
    obtain ⟨i,hi⟩ := A.cover (abstractUnitStateBase A (G.flow r (c 0)))
    let q := fun s=>abstractStatePosition A i (G.flow s (c 0))
    let v := fun s=>abstractStateVelocity A i (G.flow s (c 0))
    let j := fun s=>abstractTangentCoordinateVelocity A i (abstractActualInitialJacobi A G c s)
    obtain ⟨hq,hv⟩ := (abstractAtlasCompleteFlowGlobalGeodesic A G (c 0) r).2 i hi
    have hEL := abstractAtlasEulerLagrange A i q v r (abstractUnitStateSlit A i (G.flow r (c 0)) hi).1
      (abstractUnitStateSlit A i (G.flow r (c 0)) hi).2 hq hv
    have hJ := (abstractActualInitialJacobiChartRates A G c hc i r hi).1
    have hd := noetherDerivativeFromActualEL (abstractAtlasEnergy A i) q v j r hEL
      (hasDerivAt_pi.mp (show DifferentiableAt ℝ j r from hJ.differentiableAt).hasDerivAt) (abstractActualInitialEnergyVariationZero A G c hc i r hi)
    apply hd.congr_of_eventuallyEq
    filter_upwards [((abstractUnitStateBaseContinuous A).continuousAt.comp
      (abstractAtlasCompleteFlowContinuous A G (c 0)).continuousAt).eventually
      ((A.chart i).open_source.mem_nhds hi)] with s hs
    exact abstractActualVariationMomentumChart A G c i s hs
  exact is_const_of_deriv_eq_zero (fun r=>(hD r).differentiableAt) (fun r=>(hD r).deriv) t 0

theorem abstractActualFixedBaseVariationNormal (hc : AbstractSmoothInitialFamily A c)
    (hbase : ∀ᶠ s in nhds 0,abstractUnitStateBase A (c s)=abstractUnitStateBase A (c 0))
    (i : I) (t : ℝ) (hi : abstractUnitStateBase A (G.flow t (c 0))∈(A.chart i).source) :
    bilinear (gMatrix (abstractAtlasEnergy A i) (abstractStatePosition A i (G.flow t (c 0)))
      (abstractStateVelocity A i (G.flow t (c 0)))) (abstractStateVelocity A i (G.flow t (c 0)))
        (abstractTangentCoordinateVelocity A i (abstractActualInitialJacobi A G c t))=0 := by
  obtain ⟨k,hk⟩ := A.cover (abstractUnitStateBase A (c 0))
  have hk' : abstractUnitStateBase A (G.flow 0 (c 0))∈(A.chart k).source := by rwa [G.initial]
  have hzero : (abstractActualInitialVariationPhase A G c k 0).1=0 := by
    have hD := (abstractActualInitialVariationHasDerivAt A G c hc k 0 hk').fst
    have he : (fun s=>abstractStatePosition A k (G.flow 0 (c s)))=ᶠ[nhds 0]
        (fun _=>abstractStatePosition A k (c 0)) := by
      filter_upwards [hbase] with s hs
      unfold abstractStatePosition
      rw [G.initial,hs]
    exact HasDerivAt.unique hD ((hasDerivAt_const (0:ℝ) (abstractStatePosition A k (c 0))).congr_of_eventuallyEq he)
  have hm0 : abstractActualVariationMomentum A G c 0=0 := by
    rw [abstractActualVariationMomentumChart A G c k 0 hk',
      abstractActualInitialJacobiCoordinate A G c hc k 0 hk',hzero]
    simp
  have hm := abstractActualVariationMomentumConstant A G c hc t
  rw [hm0] at hm
  unfold abstractActualVariationMomentum at hm
  rw [abstractAtlasGramInChart A i _ _ _ rfl (abstractActualInitialJacobiBase A G c t) hi] at hm
  exact hm

end
end HomogeneousRanders
