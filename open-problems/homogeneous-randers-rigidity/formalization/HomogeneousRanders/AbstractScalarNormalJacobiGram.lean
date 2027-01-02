import HomogeneousRanders.AbstractNormalJacobiFirstPi
import HomogeneousRanders.ScalarJacobiGlobalGramExpansion

/-! Actual variable-scalar-curvature normal Jacobi Gram in the general
abstract smooth Finsler atlas. The scalar eigenvalue is the geometric
input; the global norm propagation is derived on all actual charts. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff BigOperators
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)

theorem abstractAtlasScalarJacobiMetricRates
    (γ : ℝ→AbstractManifoldUnitState A) (J : ℝ→AbstractManifoldTangent A)
    (hγ : AbstractAtlasGlobalUnitGeodesic A γ) (hJ : AbstractAtlasNormalJacobi A γ J)
    (κ : ℝ→ℝ) (hK : ∀ i t,abstractUnitStateBase A (γ t)∈(A.chart i).source →
      let q := abstractStatePosition A i (γ t)
      let v := abstractStateVelocity A i (γ t)
      let L := abstractAtlasEnergy A i
      ∀ w,bilinear (gMatrix L q v) v w=0→matrixAct (curvatureMatrix L q v) w=κ t • w)
    (i : I) (t : ℝ)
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
    HasDerivAt P (2*B t) t ∧ HasDerivAt B (E t-κ t*P t) t ∧ HasDerivAt E (-2*κ t*B t) t := by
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
  have hr := hK i t hi (j t) hjn
  have hD : HasDerivAt D (-matrixAct (N t) (D t)-κ t • j t) t := by
    change matrixAct (curvatureMatrix L (q t) (v t)) (j t) = κ t • j t at hr
    change HasDerivAt D (-matrixAct (N t) (D t)-matrixAct (curvatureMatrix L (q t) (v t)) (j t)) t at hD0
    rw [hr] at hD0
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
  have hDcov : (-matrixAct (N t) (D t)-κ t • j t)+matrixAct (N t) (D t)= -(κ t) • j t := by rw [neg_smul];abel
  have hP := covariantMetricDerivative G (N t) j j t _ _ hG hj hj
  rw [hDdef,bilinearSymmetric (G t) hGsym (j t) (D t)] at hP
  have hB := covariantMetricDerivative G (N t) D j t _ _ hG hD hj
  rw [hDcov,hDdef,bilinearSmulFirst] at hB
  have hE := covariantMetricDerivative G (N t) D D t _ _ hG hD hD
  rw [hDcov,bilinearSmulFirst,bilinearSmulSecondActual,
    bilinearSymmetric (G t) hGsym (j t) (D t)] at hE
  exact ⟨by convert hP using 1; ring,by convert hB using 1; ring,by convert hE using 1; ring⟩

def AbstractAtlasScalarAlong (γ : ℝ→AbstractManifoldUnitState A) (κ : ℝ→ℝ) : Prop :=
  ∀ i t,abstractUnitStateBase A (γ t)∈(A.chart i).source →
    let q := abstractStatePosition A i (γ t)
    let v := abstractStateVelocity A i (γ t)
    let L := abstractAtlasEnergy A i
    ∀ w,bilinear (gMatrix L q v) v w=0→matrixAct (curvatureMatrix L q v) w=κ t • w

def abstractScalarJacobiGram (γ : ℝ→AbstractManifoldUnitState A) (J : ℝ→AbstractManifoldTangent A) (t : ℝ) : ℝ :=
  abstractAtlasGram A (γ t) (J t) (J t)

def abstractScalarJacobiMixed (γ : ℝ→AbstractManifoldUnitState A) (J : ℝ→AbstractManifoldTangent A) (t : ℝ) : ℝ :=
  deriv (abstractScalarJacobiGram A γ J) t/2

def abstractScalarJacobiDerivativeGram (γ : ℝ→AbstractManifoldUnitState A) (J : ℝ→AbstractManifoldTangent A)
    (κ : ℝ→ℝ) (t : ℝ) : ℝ :=
  deriv (abstractScalarJacobiMixed A γ J) t+κ t*abstractScalarJacobiGram A γ J t

theorem abstractScalarJacobiGlobalRates
    (γ : ℝ→AbstractManifoldUnitState A) (J : ℝ→AbstractManifoldTangent A)
    (hγ : AbstractAtlasGlobalUnitGeodesic A γ) (hJ : AbstractAtlasNormalJacobi A γ J)
    (κ : ℝ→ℝ) (hK : AbstractAtlasScalarAlong A γ κ) (t : ℝ) :
    let P := abstractScalarJacobiGram A γ J
    let B := abstractScalarJacobiMixed A γ J
    let C := abstractScalarJacobiDerivativeGram A γ J κ
    HasDerivAt P (B t+B t) t ∧ HasDerivAt B (C t-κ t*P t) t ∧
      HasDerivAt C (-κ t*(B t+B t)) t := by
  let P := abstractScalarJacobiGram A γ J
  let B := abstractScalarJacobiMixed A γ J
  let C := abstractScalarJacobiDerivativeGram A γ J κ
  obtain ⟨i,hi⟩ := A.cover (abstractUnitStateBase A (γ t))
  let q := fun r=>abstractStatePosition A i (γ r)
  let v := fun r=>abstractStateVelocity A i (γ r)
  let j := fun r=>abstractTangentCoordinateVelocity A i (J r)
  let L := abstractAtlasEnergy A i
  let G := fun r=>gMatrix L (q r) (v r)
  let N := fun r=>sprayVerticalMatrix L (q r) (v r)
  let D := covariantFieldValue N j
  let p := fun r=>bilinear (G r) (j r) (j r)
  let b := fun r=>bilinear (G r) (D r) (j r)
  let c := fun r=>bilinear (G r) (D r) (D r)
  have hnear : ∀ᶠ r in nhds t,abstractUnitStateBase A (γ r)∈(A.chart i).source :=
    ((abstractUnitStateBaseContinuous A).continuousAt.comp (hγ t).1).eventually
      ((A.chart i).open_source.mem_nhds hi)
  have hP : P=ᶠ[nhds t] p := by
    filter_upwards [hnear] with r hr
    exact abstractAtlasGramInChart A i (γ r) (J r) (J r) (hJ.1 r) (hJ.1 r) hr
  have hB : B=ᶠ[nhds t] b := by
    filter_upwards [hnear,hP.eventuallyEq_nhds] with r hr he
    change deriv P r/2=b r
    rw [he.deriv_eq,(abstractAtlasScalarJacobiMetricRates A γ J hγ hJ κ hK i r hr).1.deriv]
    ring
  have hC : C=ᶠ[nhds t] c := by
    filter_upwards [hnear,hP,hB.eventuallyEq_nhds] with r hr hpr hbr
    change deriv B r+κ r*P r=c r
    rw [hbr.deriv_eq,(abstractAtlasScalarJacobiMetricRates A γ J hγ hJ κ hK i r hr).2.1.deriv,hpr]
    ring
  obtain ⟨hp,hb,hc⟩ := abstractAtlasScalarJacobiMetricRates A γ J hγ hJ κ hK i t hi
  have hPd := hp.congr_of_eventuallyEq hP
  have hBd := hb.congr_of_eventuallyEq hB
  have hCd := hc.congr_of_eventuallyEq hC
  refine ⟨?_,?_,?_⟩
  · change HasDerivAt P (B t+B t) t;rw [hB.eq_of_nhds];convert hPd using 1; ring
  · change HasDerivAt B (C t-κ t*P t) t;rw [hC.eq_of_nhds,hP.eq_of_nhds];exact hBd
  · change HasDerivAt C (-κ t*(B t+B t)) t;rw [hB.eq_of_nhds];convert hCd using 1; ring

theorem abstractScalarJacobiDerivativeGramAtZeroOfField
    (γ : ℝ→AbstractManifoldUnitState A) (J : ℝ→AbstractManifoldTangent A)
    (hγ : AbstractAtlasGlobalUnitGeodesic A γ) (hJ : AbstractAtlasNormalJacobi A γ J)
    (κ : ℝ→ℝ) (hK : AbstractAtlasScalarAlong A γ κ) (t : ℝ)
    (hzero : abstractNormalJacobiZeroAt A γ J t)
    (i : I) (hi : abstractUnitStateBase A (γ t)∈(A.chart i).source) :
    abstractScalarJacobiMixed A γ J t=0 ∧ abstractScalarJacobiDerivativeGram A γ J κ t=
      bilinear (gMatrix (abstractAtlasEnergy A i) (abstractStatePosition A i (γ t))
        (abstractStateVelocity A i (γ t)))
        (deriv (fun r=>abstractTangentCoordinateVelocity A i (J r)) t)
        (deriv (fun r=>abstractTangentCoordinateVelocity A i (J r)) t) := by
  let P := abstractScalarJacobiGram A γ J
  let B := abstractScalarJacobiMixed A γ J
  let C := abstractScalarJacobiDerivativeGram A γ J κ
  let q := fun r=>abstractStatePosition A i (γ r)
  let v := fun r=>abstractStateVelocity A i (γ r)
  let j := fun r=>abstractTangentCoordinateVelocity A i (J r)
  let L := abstractAtlasEnergy A i
  let G := fun r=>gMatrix L (q r) (v r)
  let N := fun r=>sprayVerticalMatrix L (q r) (v r)
  let D := covariantFieldValue N j
  let p := fun r=>bilinear (G r) (j r) (j r)
  let b := fun r=>bilinear (G r) (D r) (j r)
  let c := fun r=>bilinear (G r) (D r) (D r)
  have hnear : ∀ᶠ r in nhds t,abstractUnitStateBase A (γ r)∈(A.chart i).source :=
    ((abstractUnitStateBaseContinuous A).continuousAt.comp (hγ t).1).eventually
      ((A.chart i).open_source.mem_nhds hi)
  have hP : P=ᶠ[nhds t] p := by
    filter_upwards [hnear] with r hr
    exact abstractAtlasGramInChart A i (γ r) (J r) (J r) (hJ.1 r) (hJ.1 r) hr
  have hB : B=ᶠ[nhds t] b := by
    filter_upwards [hnear,hP.eventuallyEq_nhds] with r hr he
    change deriv P r/2=b r
    rw [he.deriv_eq,(abstractAtlasScalarJacobiMetricRates A γ J hγ hJ κ hK i r hr).1.deriv]
    ring
  have hC : C=ᶠ[nhds t] c := by
    filter_upwards [hnear,hP,hB.eventuallyEq_nhds] with r hr hpr hbr
    change deriv B r+κ r*P r=c r
    rw [hbr.deriv_eq,(abstractAtlasScalarJacobiMetricRates A γ J hγ hJ κ hK i r hr).2.1.deriv,hpr]
    ring
  have hj0 : j t=0 := hzero i hi
  have hd : D t=deriv j t := by unfold D covariantFieldValue;simp [hj0,matrixAct,funext_iff]
  change B t=0 ∧ C t=_
  rw [hB.eq_of_nhds,hC.eq_of_nhds]
  unfold b c
  rw [hj0,hd]
  simp [bilinear]
  rfl

end
end HomogeneousRanders
