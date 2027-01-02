import HomogeneousRanders.AbstractActualFrameCurvature

/-! The genuine variable-chart normal Jacobi tensor in the actual
parallel frame satisfies the exact finite matrix ODE Y'=V,V'=-RY.
All frame pairings are registered against the intrinsic atlas. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff BigOperators
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
  (z : AbstractManifoldUnitState A)
local notation "γ" => (fun r=>G.flow r z)
local notation "x" => (fun r=>abstractUnitStateBase A (G.flow r z))
local notation "qAt" => (fun i r=>abstractStatePosition A i (G.flow r z))
local notation "vAt" => (fun i r=>abstractStateVelocity A i (G.flow r z))
local notation "lAt" => (fun i=>abstractAtlasEnergy A i)
local notation "hAt" => (fun i r=>gMatrix (lAt i) (qAt i r) (vAt i r))
local notation "nAt" => (fun i r=>sprayVerticalMatrix (lAt i) (qAt i r) (vAt i r))
local notation "rAt" => (fun i r=>curvatureMatrix (lAt i) (qAt i r) (vAt i r))

def abstractActualJacobiCovariantChart (J : ℝ→AbstractManifoldTangent A) (i : I) (t : ℝ) : Vec (Fin n) :=
  covariantFieldValue (nAt i) (fun r=>abstractTangentCoordinateVelocity A i (J r)) t

theorem abstractActualJacobiCovariantChartTransition
    (J : ℝ→AbstractManifoldTangent A) (hJ : AbstractAtlasNormalJacobi A γ J)
    (i j : I) (t : ℝ) (hi : x t∈(A.chart i).source) (hj : x t∈(A.chart j).source) :
    abstractActualJacobiCovariantChart A G z J j t=
      fderiv ℝ (abstractChartTransition A i j) (qAt i t) (abstractActualJacobiCovariantChart A G z J i t) := by
  have h := abstractCrossChartJacobiCovariantRegistration A γ J
    (abstractAtlasCompleteFlowGlobalGeodesic A G z) hJ i j t hi hj
  obtain ⟨hqi,hvi⟩ := abstractUnitStateSlit A i (γ t) hi
  obtain ⟨hqj,hvj⟩ := abstractUnitStateSlit A j (γ t) hj
  dsimp only [coordinateCovariantAt] at h
  rw [abstractAtlasSprayVerticalFDeriv A i _ _ _ hqi hvi,
    abstractAtlasSprayVerticalFDeriv A j _ _ _ hqj hvj] at h
  exact h

theorem abstractActualJacobiCovariantRate
    (J : ℝ→AbstractManifoldTangent A) (hJ : AbstractAtlasNormalJacobi A γ J)
    (i : I) (t : ℝ) (hi : x t∈(A.chart i).source) :
    HasDerivAt (abstractActualJacobiCovariantChart A G z J i)
      (-matrixAct (nAt i t) (abstractActualJacobiCovariantChart A G z J i t)-
      matrixAct (rAt i t) (abstractTangentCoordinateVelocity A i (J t))) t := by
  let j := fun r=>abstractTangentCoordinateVelocity A i (J r)
  obtain ⟨hq,hv⟩ := (abstractAtlasCompleteFlowGlobalGeodesic A G z t).2 i hi
  obtain ⟨hqt,hvt⟩ := abstractUnitStateSlit A i (γ t) hi
  obtain ⟨hjs,hNormal,hLin⟩ := hJ.2 i t hi
  have hj : HasDerivAt j (deriv j t) t := (hjs.differentiableAt (by simp)).hasDerivAt
  have hjd : HasDerivAt (deriv j) (deriv (deriv j) t) t :=
    by
      have hs : ContDiffAt ℝ 1 (fderiv ℝ j) t :=
        (show ContDiffAt ℝ ∞ j t from hjs).fderiv_right (by
          exact WithTop.coe_le_coe.mpr (le_top : ((1:ℕ∞)+1) ≤ ⊤))
      have hd : ContDiffAt ℝ 1 (deriv j) t := by
        simpa only [fderiv_deriv] using hs.clm_apply
          (show ContDiffAt ℝ 1 (fun _ : ℝ=>(1:ℝ)) t from contDiffAt_const)
      exact (hd.differentiableAt (by simp)).hasDerivAt
  dsimp only at hLin
  exact abstractAtlasJacobiCovariantDerivative A i (qAt i) (vAt i) j (deriv j) t hqt hvt hq hv hj
    (by rwa [hLin] at hjd)

theorem abstractActualJacobiCovariantNormal
    (J : ℝ→AbstractManifoldTangent A) (hJ : AbstractAtlasNormalJacobi A γ J)
    (i : I) (t : ℝ) (hi : x t∈(A.chart i).source) :
    bilinear (hAt i t) (vAt i t) (abstractActualJacobiCovariantChart A G z J i t)=0 := by
  let j := fun r=>abstractTangentCoordinateVelocity A i (J r)
  obtain ⟨hq,hv⟩ := (abstractAtlasCompleteFlowGlobalGeodesic A G z t).2 i hi
  obtain ⟨hqt,hvt⟩ := abstractUnitStateSlit A i (γ t) hi
  obtain ⟨hjs,_,_⟩ := hJ.2 i t hi
  have hV : HasDerivAt (vAt i) (-matrixAct (nAt i t) (vAt i t)) t := by
    rw [abstractAtlasSprayEuler A i _ _ hqt hvt]
    simpa [neg_smul] using hv
  have hH : ∀ k l,HasDerivAt (fun r=>hAt i r k l) (((nAt i t).transpose*hAt i t+hAt i t*nAt i t) k l) t := by
    intro k l
    have h := chartMetricEntryAlongGeodesic (lAt i) (qAt i) (vAt i) t k l hq hv (abstractAtlasEnergySmooth A i _ _ hqt hvt)
    rwa [←abstractAtlasMetricAlongGeodesic A i (qAt i) (vAt i) t hqt hvt hq hv] at h
  have h := covariantMetricDerivative (hAt i) (nAt i t) (vAt i) j t _
    (deriv j t) hH hV (hjs.differentiableAt (by simp)).hasDerivAt
  have hNear : (fun r=>bilinear (hAt i r) (vAt i r) (j r))=ᶠ[nhds t](fun _=>0) := by
    filter_upwards [((abstractUnitStateBaseContinuous A).comp (abstractAtlasCompleteFlowContinuous A G z)).continuousAt.eventually
      ((A.chart i).open_source.mem_nhds hi)] with r hr
    exact (hJ.2 i r hr).2.1
  have hz := h.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hNear)
  simpa [abstractActualJacobiCovariantChart,covariantFieldValue,j,bilinear] using hz

variable (E J : Fin (n-1)→ℝ→AbstractManifoldTangent A)
  (hE : ∀ j,AbstractActualParallelFieldOn A G z (E j) (Icc (-1) (Real.pi+1)))
  (hJ : ∀ k,AbstractAtlasNormalJacobi A (fun r=>G.flow r z) (J k))
local notation "eAt" => (fun i k t=>abstractTangentCoordinateVelocity A i (E k t))
local notation "jAt" => (fun i k t=>abstractTangentCoordinateVelocity A i (J k t))

def abstractActualFrameY (t : ℝ) : Matrix (Fin (n-1)) (Fin (n-1)) ℝ :=
  fun k l=>abstractAtlasGram A (γ t) (J l t) (E k t)

def abstractActualFrameVChart (i : I) (t : ℝ) : Matrix (Fin (n-1)) (Fin (n-1)) ℝ :=
  fun k l=>bilinear (hAt i t) (abstractActualJacobiCovariantChart A G z (J l) i t) (eAt i k t)

def abstractActualFrameV (t : ℝ) : Matrix (Fin (n-1)) (Fin (n-1)) ℝ :=
  abstractActualFrameVChart A G z E J (Classical.choose (A.cover (x t))) t

include hE hJ in
theorem abstractActualFrameVRegistration (i : I) (t : ℝ) (hi : x t∈(A.chart i).source) :
    abstractActualFrameV A G z E J t=abstractActualFrameVChart A G z E J i t := by
  let k := Classical.choose (A.cover (x t))
  have hk : x t∈(A.chart k).source := Classical.choose_spec (A.cover _)
  ext a b
  let D := fderiv ℝ (abstractChartTransition A k i) (qAt k t)
  have he : eAt i a t=D (eAt k a t) := by
    have h := abstractTangentCoordinateTransition A (E a t) k i (by rw [(hE a).1 t];exact hk)
      (by rw [(hE a).1 t];exact hi)
    rw [(hE a).1 t] at h
    exact h
  have hP := abstractStatePhaseTransition A k i (γ t) hk hi
  have hQ : qAt i t=abstractChartTransition A k i (qAt k t) := congrArg Prod.fst hP
  have hV : vAt i t=D (vAt k t) := congrArg Prod.snd hP
  obtain ⟨hqt,hvt⟩ := abstractUnitStateSlit A k (γ t) hk
  have hi' : (A.chart k).symm (qAt k t)∈(A.chart i).source := by
    change (A.chart k).symm (A.chart k (x t))∈_
    rw [(A.chart k).left_inv hk];exact hi
  change bilinear (hAt k t) (abstractActualJacobiCovariantChart A G z (J b) k t) (eAt k a t)=
    bilinear (hAt i t) (abstractActualJacobiCovariantChart A G z (J b) i t) (eAt i a t)
  rw [abstractActualJacobiCovariantChartTransition A G z (J b) (hJ b) k i t hk hi,he]
  change bilinear (hAt k t) (abstractActualJacobiCovariantChart A G z (J b) k t) (eAt k a t)=
    bilinear (gMatrix (abstractAtlasEnergy A i) (abstractStatePosition A i (G.flow t z))
      (abstractStateVelocity A i (G.flow t z)))
      (D (abstractActualJacobiCovariantChart A G z (J b) k t)) (D (eAt k a t))
  change abstractStatePosition A i (G.flow t z)=_ at hQ
  change abstractStateVelocity A i (G.flow t z)=_ at hV
  rw [hQ,hV]
  exact (abstractAtlasGramTransition A k i (qAt k t) (vAt k t) _ _ hqt hi' hvt).symm

include hE hJ in
theorem abstractActualFrameYRegistration (i : I) (t : ℝ) (hi : x t∈(A.chart i).source)
    (a b : Fin (n-1)) :
    abstractActualFrameY A G z E J t a b=bilinear (hAt i t) (jAt i b t) (eAt i a t) :=
  abstractAtlasGramInChart A i (γ t) (J b t) (E a t) ((hJ b).1 t) ((hE a).1 t) hi

include hE hJ in
theorem abstractActualFrameJacobiRates (hn : 1≤n)
    (hNormal : ∀ j t,t∈Icc 0 Real.pi→abstractAtlasGram A (γ t) (γ t).val (E j t)=0)
    (hGram : ∀ a b t,t∈Icc 0 Real.pi→abstractAtlasGram A (γ t) (E a t) (E b t)=if a=b then 1 else 0)
    (t : ℝ) (ht : t∈Icc 0 Real.pi) (a b : Fin (n-1)) :
    HasDerivAt (fun r=>abstractActualFrameY A G z E J r a b) (abstractActualFrameV A G z E J t a b) t ∧
    HasDerivAt (fun r=>abstractActualFrameV A G z E J r a b)
      ((-abstractActualCurvatureFrame A G z E t*abstractActualFrameY A G z E J t) a b) t := by
  obtain ⟨i,hi⟩ := A.cover (x t)
  let U := fun r=>jAt i b r
  let W := fun r=>eAt i a r
  let C := abstractActualJacobiCovariantChart A G z (J b) i
  obtain ⟨hq,hv⟩ := (abstractAtlasCompleteFlowGlobalGeodesic A G z t).2 i hi
  obtain ⟨hqt,hvt⟩ := abstractUnitStateSlit A i (γ t) hi
  have hW := abstractActualParallelTimeDerivative A G z (-1) (Real.pi+1) (E a) (hE a)
    t ⟨by linarith [ht.1],by linarith [ht.2]⟩ i hi
  have hW' : HasDerivAt W (-matrixAct (nAt i t) (W t)) t := by
    simpa [W,abstractActualParallelCoefficient,abstractAtlasSprayVerticalFDeriv A i _ _ _ hqt hvt] using hW
  have hU : HasDerivAt U (deriv U t) t := ((hJ b).2 i t hi).1.differentiableAt (by simp) |>.hasDerivAt
  have hC := abstractActualJacobiCovariantRate A G z (J b) (hJ b) i t hi
  have hH : ∀ k l,HasDerivAt (fun r=>hAt i r k l) (((nAt i t).transpose*hAt i t+hAt i t*nAt i t) k l) t := by
    intro k l
    have h := chartMetricEntryAlongGeodesic (lAt i) (qAt i) (vAt i) t k l hq hv (abstractAtlasEnergySmooth A i _ _ hqt hvt)
    rwa [←abstractAtlasMetricAlongGeodesic A i (qAt i) (vAt i) t hqt hvt hq hv] at h
  have h1 := covariantMetricDerivative (hAt i) (nAt i t) U W t _ _ hH hU hW'
  have h2 := covariantMetricDerivative (hAt i) (nAt i t) C W t _ _ hH hC hW'
  have hNear : ∀ᶠ r in nhds t,x r∈(A.chart i).source :=
    ((abstractUnitStateBaseContinuous A).comp (abstractAtlasCompleteFlowContinuous A G z)).continuousAt.eventually
      ((A.chart i).open_source.mem_nhds hi)
  have hY : (fun r=>abstractActualFrameY A G z E J r a b)=ᶠ[nhds t]
      (fun r=>bilinear (hAt i r) (U r) (W r)) := by
    filter_upwards [hNear] with r hr
    exact abstractActualFrameYRegistration A G z E J hE hJ i r hr a b
  have hV : (fun r=>abstractActualFrameV A G z E J r a b)=ᶠ[nhds t]
      (fun r=>bilinear (hAt i r) (C r) (W r)) := by
    filter_upwards [hNear] with r hr
    exact congrArg (fun M : Matrix (Fin (n-1)) (Fin (n-1)) ℝ=>M a b)
      (abstractActualFrameVRegistration A G z E J hE hJ i r hr)
  have hN : ∀ k,bilinear (hAt i t) (vAt i t) (eAt i k t)=0 := by
    intro k
    have h := hNormal k t ht
    rw [abstractAtlasGramInChart A i _ _ _ rfl ((hE k).1 t) hi] at h
    exact h
  have hG : ∀ k l,bilinear (hAt i t) (eAt i k t) (eAt i l t)=if k=l then 1 else 0 := by
    intro k l
    have h := hGram k l t ht
    rw [abstractAtlasGramInChart A i _ _ _ ((hE k).1 t) ((hE l).1 t) hi] at h
    exact h
  have hExp : U t=∑ k,abstractActualFrameY A G z E J t k b • eAt i k t := by
    have hh := actualNormalFrameReconstruction hn (hAt i t) (vAt i t) (U t) (fun k=>eAt i k t)
      (abstractAtlasMetricSymmetric A i _ _ hqt hvt) (abstractActualUnitHessianOne A G z i t hi)
      ((hJ b).2 i t hi).2.1 hN hG
    simp only [abstractActualFrameYRegistration A G z E J hE hJ i t hi]
    exact hh
  have hRate : bilinear (hAt i t) (matrixAct (rAt i t) (U t)) (W t)=
      (abstractActualCurvatureFrame A G z E t*abstractActualFrameY A G z E J t) a b := by
    rw [hExp,actualMatrixActSum,actualBilinearSumFirst,
      abstractActualCurvatureFrameRegistration A G z E (fun k=> (hE k).1) i t hi]
    rw [Matrix.mul_apply]
    unfold abstractActualCurvatureFrameChart
    apply Finset.sum_congr rfl
    intro k _
    ring
  constructor
  · have hd := h1.congr_of_eventuallyEq hY
    rw [hV.eq_of_nhds]
    simpa [abstractActualJacobiCovariantChart,covariantFieldValue,C,U,W,bilinear] using hd
  · have hd := h2.congr_of_eventuallyEq hV
    rw [show -matrixAct (nAt i t) (C t)-matrixAct (rAt i t) (U t)+matrixAct (nAt i t) (C t)=
      -matrixAct (rAt i t) (U t) by abel] at hd
    rw [neg_add_cancel,←neg_one_smul ℝ (matrixAct (rAt i t) (U t)),bilinearSmulFirst,hRate] at hd
    simpa [Matrix.neg_mul,bilinear] using hd

end
end HomogeneousRanders
