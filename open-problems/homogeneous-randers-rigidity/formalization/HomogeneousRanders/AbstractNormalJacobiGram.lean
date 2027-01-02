import HomogeneousRanders.AbstractAtlasGram

/-! Intrinsic normal Jacobi fields in the general Finsler atlas.
The fundamental tensor was transported through genuine chart
changes in AbstractAtlasGram, so its norm is an actual global
function. Constant unit flag curvature forces the exact scalar
third-order norm equation rather than assuming sine behaviour. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff BigOperators
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)

def AbstractAtlasGlobalUnitGeodesic (γ : ℝ→AbstractManifoldUnitState A) : Prop :=
  ∀ t,AbstractAtlasGeodesicAt A γ t

def AbstractAtlasNormalJacobi
    (γ : ℝ→AbstractManifoldUnitState A) (J : ℝ→AbstractManifoldTangent A) : Prop :=
  (∀ t,abstractTangentBase A (J t)=abstractUnitStateBase A (γ t)) ∧
  ∀ i t,abstractUnitStateBase A (γ t)∈(A.chart i).source →
    let q := fun r=>abstractStatePosition A i (γ r)
    let v := fun r=>abstractStateVelocity A i (γ r)
    let j := fun r=>abstractTangentCoordinateVelocity A i (J r)
    let L := abstractAtlasEnergy A i
    ContDiffAt ℝ ∞ j t ∧
    bilinear (gMatrix L (q t) (v t)) (v t) (j t)=0 ∧
    deriv (deriv j) t=(-2:ℝ) •
      (matrixAct (sprayBaseMatrix L (q t) (v t)) (j t)+
        matrixAct (sprayVerticalMatrix L (q t) (v t)) (deriv j t))

theorem abstractAtlasUnitCoordinateNorm (i : I) (x : AbstractManifoldUnitState A)
    (hx : abstractUnitStateBase A x∈(A.chart i).source) :
    A.norm i (abstractStatePosition A i x) (abstractStateVelocity A i x)=1 := by
  have h : x.val∈range (abstractTangentChartMap A i) := by rw [abstractTangentChartRange];exact hx
  obtain ⟨w,hw⟩ := h
  have hunit := x.property
  rw [←hw] at hunit
  have hpos : abstractStatePosition A i x=w.1.val := by
    unfold abstractStatePosition abstractUnitStateBase
    change A.chart i (abstractTangentBase A x.val)=w.1.val
    rw [←hw];exact (A.chart i).right_inv w.1.property
  have hvel : abstractStateVelocity A i x=w.2 := by unfold abstractStateVelocity;rw [←hw,abstractTangentCoordinateVelocitySame]
  rw [hpos,hvel]
  exact hunit

theorem abstractAtlasConstantJacobiMetricRates
    (γ : ℝ→AbstractManifoldUnitState A) (J : ℝ→AbstractManifoldTangent A)
    (hγ : AbstractAtlasGlobalUnitGeodesic A γ) (hJ : AbstractAtlasNormalJacobi A γ J)
    (hK : AbstractAtlasConstantFlag A 1) (i : I) (t : ℝ)
    (hi : abstractUnitStateBase A (γ t)∈(A.chart i).source) :
    let q := fun r=>abstractStatePosition A i (γ r)
    let v := fun r=>abstractStateVelocity A i (γ r)
    let j := fun r=>abstractTangentCoordinateVelocity A i (J r)
    let L := abstractAtlasEnergy A i
    let G := fun r=>gMatrix L (q r) (v r)
    let N := fun r=>sprayVerticalMatrix L (q r) (v r)
    let D := covariantFieldValue N j
    let P := fun r=>bilinear (G r) (j r) (j r)
    let B := fun r=>bilinear (G r) (D r) (j r)
    let E := fun r=>bilinear (G r) (D r) (D r)
    HasDerivAt P (2*B t) t ∧ HasDerivAt B (E t-P t) t ∧ HasDerivAt E (-2*B t) t := by
  let q := fun r=>abstractStatePosition A i (γ r)
  let v := fun r=>abstractStateVelocity A i (γ r)
  let j := fun r=>abstractTangentCoordinateVelocity A i (J r)
  let L := abstractAtlasEnergy A i
  let G := fun r=>gMatrix L (q r) (v r)
  let N := fun r=>sprayVerticalMatrix L (q r) (v r)
  let D := covariantFieldValue N j
  let P := fun r=>bilinear (G r) (j r) (j r)
  let B := fun r=>bilinear (G r) (D r) (j r)
  let E := fun r=>bilinear (G r) (D r) (D r)
  obtain ⟨hq,hv⟩ := (hγ t).2 i hi
  obtain ⟨hjs,hjn,hjlin⟩ := hJ.2 i t hi
  obtain ⟨hqt,hvt⟩ := abstractUnitStateSlit A i (γ t) hi
  have hj : HasDerivAt j (deriv j t) t := (hjs.differentiableAt (by simp)).hasDerivAt
  have hjd : HasDerivAt (deriv j) (deriv (deriv j) t) t :=
    (show ContDiffAt ℝ ∞ (deriv j) t from (hjs.fderiv_right (m:=∞) (by simp)).clm_apply (contDiffAt_const (c:=(1:ℝ)))).differentiableAt (by simp) |>.hasDerivAt
  have hD0 := abstractAtlasJacobiCovariantDerivative A i q v j (deriv j) t hqt hvt hq hv hj
    (by rwa [hjlin] at hjd)
  have hr := abstractAtlasNormalCurvature A i q v t hqt hvt hq hv
    (abstractAtlasUnitCoordinateNorm A i (γ t) hi) 1 hK (j t) hjn
  have hD : HasDerivAt D (-matrixAct (N t) (D t)-j t) t := by
    dsimp only at hD0
    rw [hr,one_smul] at hD0
    exact hD0
  have hG : ∀ a b,HasDerivAt (fun r=>G r a b)
      (((N t).transpose*G t+G t*N t) a b) t := by
    intro a b
    have h := chartMetricEntryAlongGeodesic L q v t a b hq hv
      (abstractAtlasEnergySmooth A i (q t) (v t) hqt hvt)
    rw [←abstractAtlasMetricAlongGeodesic A i q v t hqt hvt hq hv] at h
    exact h
  have hGsym : (G t).transpose=G t := abstractAtlasMetricSymmetric A i (q t) (v t) hqt hvt
  have hDdef : deriv j t+matrixAct (N t) (j t)=D t := rfl
  have hDcov : (-matrixAct (N t) (D t)-j t)+matrixAct (N t) (D t)= -j t := by abel
  have hP := covariantMetricDerivative G (N t) j j t _ _ hG hj hj
  rw [hDdef,bilinearSymmetric (G t) hGsym (j t) (D t)] at hP
  have hB := covariantMetricDerivative G (N t) D j t _ _ hG hD hj
  rw [hDcov,hDdef,←neg_one_smul ℝ (j t),bilinearSmulFirst] at hB
  have hE := covariantMetricDerivative G (N t) D D t _ _ hG hD hD
  rw [hDcov,←neg_one_smul ℝ (j t),bilinearSmulFirst,bilinearSmulSecondActual,
    bilinearSymmetric (G t) hGsym (j t) (D t)] at hE
  exact ⟨by convert hP using 1; ring,by convert hB using 1; ring,by convert hE using 1; ring⟩

theorem abstractAtlasConstantJacobiNormRates
    (γ : ℝ→AbstractManifoldUnitState A) (J : ℝ→AbstractManifoldTangent A)
    (hγ : AbstractAtlasGlobalUnitGeodesic A γ) (hJ : AbstractAtlasNormalJacobi A γ J)
    (hK : AbstractAtlasConstantFlag A 1) :
    let N := fun r=>abstractAtlasGram A (γ r) (J r) (J r)
    ∀ t,HasDerivAt N (deriv N t) t ∧
      HasDerivAt (deriv N) (deriv (deriv N) t) t ∧
      HasDerivAt (deriv (deriv N)) (-4*deriv N t) t := by
  dsimp only
  let N := fun r=>abstractAtlasGram A (γ r) (J r) (J r)
  intro t
  obtain ⟨i,hi⟩ := A.cover (abstractUnitStateBase A (γ t))
  let q := fun r=>abstractStatePosition A i (γ r)
  let v := fun r=>abstractStateVelocity A i (γ r)
  let j := fun r=>abstractTangentCoordinateVelocity A i (J r)
  let L := abstractAtlasEnergy A i
  let G := fun r=>gMatrix L (q r) (v r)
  let C := fun r=>sprayVerticalMatrix L (q r) (v r)
  let D := covariantFieldValue C j
  let P := fun r=>bilinear (G r) (j r) (j r)
  let B := fun r=>bilinear (G r) (D r) (j r)
  let E := fun r=>bilinear (G r) (D r) (D r)
  have hnear : ∀ᶠ r in nhds t,abstractUnitStateBase A (γ r)∈(A.chart i).source :=
    ((abstractUnitStateBaseContinuous A).continuousAt.comp (hγ t).1).eventually
      ((A.chart i).open_source.mem_nhds hi)
  have hNP : N=ᶠ[nhds t] P := by
    filter_upwards [hnear] with r hr
    exact abstractAtlasGramInChart A i (γ r) (J r) (J r) (hJ.1 r) (hJ.1 r) hr
  have h1 : deriv N=ᶠ[nhds t](fun r=>2*B r) := by
    filter_upwards [hnear,hNP.eventuallyEq_nhds] with r hr he
    exact he.deriv_eq.trans (abstractAtlasConstantJacobiMetricRates A γ J hγ hJ hK i r hr).1.deriv
  have h2 : deriv (deriv N)=ᶠ[nhds t](fun r=>2*(E r-P r)) := by
    filter_upwards [hnear,h1.eventuallyEq_nhds] with r hr he
    exact he.deriv_eq.trans (((abstractAtlasConstantJacobiMetricRates A γ J hγ hJ hK i r hr).2.1).const_mul 2).deriv
  obtain ⟨hPd,hBd,hEd⟩ := abstractAtlasConstantJacobiMetricRates A γ J hγ hJ hK i t hi
  have hNd := hPd.congr_of_eventuallyEq hNP
  have hNdd := (hBd.const_mul 2).congr_of_eventuallyEq h1
  have hNddd := ((hEd.sub hPd).const_mul 2).congr_of_eventuallyEq h2
  have heq : 2*(-2*B t-2*B t)= -4*deriv N t := by rw [h1.eq_of_nhds];ring
  exact ⟨hNd.differentiableAt.hasDerivAt,hNdd.differentiableAt.hasDerivAt,
    by rwa [heq] at hNddd⟩

end
end HomogeneousRanders
