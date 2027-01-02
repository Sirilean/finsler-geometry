import HomogeneousRanders.AbstractActualJacobiLinearCombination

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
local notation "hAt" => (fun i r=>gMatrix (abstractAtlasEnergy A i) (qAt i r) (vAt i r))
local notation "rAt" => (fun i r=>curvatureMatrix (abstractAtlasEnergy A i) (qAt i r) (vAt i r))

theorem abstractActualCurvatureSelfAdjoint
    (i : I) (t : ℝ) (hi : x t∈(A.chart i).source) (u w : Vec (Fin n)) :
    bilinear (hAt i t) (matrixAct (rAt i t) u) w=
      bilinear (hAt i t) u (matrixAct (rAt i t) w) := by
  obtain ⟨hqt,hvt⟩ := abstractUnitStateSlit A i (γ t) hi
  obtain ⟨hq,hv⟩ := (abstractAtlasCompleteFlowGlobalGeodesic A G z t).2 i hi
  have hG := abstractAtlasMetricSymmetric A i _ _ hqt hvt
  have hGR := abstractAtlasCurvatureSelfAdjointAlongGeodesic A i (qAt i) (vAt i) t hqt hvt hq hv
  rw [bilinearSymmetric _ hG (matrixAct (rAt i t) u) w,bilinearMatrixPairing,bilinearMatrixPairing,
    ←matrixActMulActual,←matrixActMulActual,←bilinearMatrixPairing,←bilinearMatrixPairing]
  exact bilinearSymmetric _ hGR w u

variable (E : Fin (n-1)→ℝ→AbstractManifoldTangent A)
  (hE : ∀ j,AbstractActualParallelFieldOn A G z (E j) (Icc (-1) (Real.pi+1)))
local notation "eAt" => (fun i j r=>abstractTangentCoordinateVelocity A i (E j r))

include hE in
theorem abstractActualCurvatureFrameSymmetric (t : ℝ) :
    (abstractActualCurvatureFrame A G z E t).transpose=abstractActualCurvatureFrame A G z E t := by
  obtain ⟨i,hi⟩ := A.cover (x t)
  obtain ⟨hqt,hvt⟩ := abstractUnitStateSlit A i (γ t) hi
  rw [abstractActualCurvatureFrameRegistration A G z E (fun k=>(hE k).1) i t hi]
  ext a b
  change bilinear (hAt i t) (matrixAct (rAt i t) (eAt i a t)) (eAt i b t) =
    bilinear (hAt i t) (matrixAct (rAt i t) (eAt i b t)) (eAt i a t)
  calc
    _ = bilinear (hAt i t) (eAt i a t) (matrixAct (rAt i t) (eAt i b t)) :=
      abstractActualCurvatureSelfAdjoint A G z i t hi _ _
    _ = _ := bilinearSymmetric _ (abstractAtlasMetricSymmetric A i _ _ hqt hvt) _ _

include hE in
theorem abstractActualCurvatureFrameContinuousOn (a b : Fin (n-1)) :
    ContinuousOn (fun r=>abstractActualCurvatureFrame A G z E r a b) (Icc 0 Real.pi) := by
  intro t ht
  obtain ⟨i,hi⟩ := A.cover (x t)
  have hEder (j : Fin (n-1)) := abstractActualParallelTimeDerivative A G z (-1) (Real.pi+1)
    (E j) (hE j) t ⟨by linarith [ht.1],by linarith [ht.2]⟩ i hi
  obtain ⟨hqt,hvt⟩ := abstractUnitStateSlit A i (γ t) hi
  obtain ⟨hq,hv⟩ := (abstractAtlasCompleteFlowGlobalGeodesic A G z t).2 i hi
  have hH : ∀ k l,ContinuousAt (fun r=>hAt i r k l) t := fun k l=>
    (chartMetricEntryAlongGeodesic (abstractAtlasEnergy A i) (qAt i) (vAt i) t k l hq hv
      (abstractAtlasEnergySmooth A i _ _ hqt hvt)).continuousAt
  have hPhase : ContinuousAt (fun r : ℝ => (qAt i r, vAt i r)) t :=
    (hq.prodMk hv).continuousAt
  have hR : ∀ k l,ContinuousAt (fun r=>rAt i r k l) t := by
    intro k l
    have hSmooth : ContinuousAt
        (fun p : Vec (Fin n) × Vec (Fin n) =>
          curvatureMatrix (abstractAtlasEnergy A i) p.1 p.2 k l)
        (qAt i t, vAt i t) :=
      (abstractAtlasCurvatureEntriesSmooth A i _ _ hqt hvt k l).continuousAt
    change ContinuousAt ((fun p : Vec (Fin n) × Vec (Fin n) =>
      curvatureMatrix (abstractAtlasEnergy A i) p.1 p.2 k l) ∘
      (fun r : ℝ => (qAt i r, vAt i r))) t
    exact ContinuousAt.comp
      (f := fun r : ℝ => (qAt i r, vAt i r))
      (g := fun p : Vec (Fin n) × Vec (Fin n) =>
        curvatureMatrix (abstractAtlasEnergy A i) p.1 p.2 k l)
      hSmooth hPhase
  have hEc : ∀ j,ContinuousAt (eAt i j) t := fun j=>(hEder j).continuousAt
  have hEcoord (j : Fin (n-1)) (k : Fin n) :
      ContinuousAt (fun r=>eAt i j r k) t :=
    (continuousAt_pi.mp (hEc j)) k
  have hSum (S : Finset (Fin n)) (f : Fin n → ℝ → ℝ)
      (hf : ∀ k, ContinuousAt (f k) t) :
      ContinuousAt (fun r => ∑ k ∈ S, f k r) t := by
    classical
    induction S using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using
        (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) t)
    | @insert k S hk ih =>
      simpa only [Finset.sum_insert hk] using (hf k).add ih
  have hAct (k : Fin n) :
      ContinuousAt (fun r=>∑ j, rAt i r k j * eAt i b r j) t :=
    hSum Finset.univ (fun j r=>rAt i r k j * eAt i b r j)
      (fun j=>(hR k j).mul (hEcoord b j))
  have hC : ContinuousAt (fun r=>abstractActualCurvatureFrameChart A G z E i r a b) t := by
    change ContinuousAt (fun r=>∑ k, ∑ l,
      hAt i r k l * (∑ j, rAt i r k j * eAt i b r j) * eAt i a r l) t
    exact hSum Finset.univ (fun k r=>∑ l,
      hAt i r k l * (∑ j, rAt i r k j * eAt i b r j) * eAt i a r l)
      (fun k=>hSum Finset.univ (fun l r=>
        hAt i r k l * (∑ j, rAt i r k j * eAt i b r j) * eAt i a r l)
        (fun l=>((hH k l).mul (hAct k)).mul (hEcoord a l)))
  have hNear : (fun r=>abstractActualCurvatureFrame A G z E r a b)=ᶠ[nhds t]
      (fun r=>abstractActualCurvatureFrameChart A G z E i r a b) := by
    filter_upwards [((abstractUnitStateBaseContinuous A).comp (abstractAtlasCompleteFlowContinuous A G z)).continuousAt.eventually
      ((A.chart i).open_source.mem_nhds hi)] with r hr
    exact congrArg (fun M : Matrix (Fin (n-1)) (Fin (n-1)) ℝ=>M a b)
      (abstractActualCurvatureFrameRegistration A G z E (fun k=>(hE k).1) i r hr)
  exact (hC.congr_of_eventuallyEq hNear).continuousWithinAt

include hE in
theorem abstractActualCurvatureFrameIdentityFlag (hn : 1≤n)
    (i : I) (t : ℝ) (hi : x t∈(A.chart i).source)
    (hN : ∀ j,bilinear (hAt i t) (vAt i t) (eAt i j t)=0)
    (hGram : ∀ a b,bilinear (hAt i t) (eAt i a t) (eAt i b t)=if a=b then 1 else 0)
    (hId : abstractActualCurvatureFrame A G z E t=1) :
    FlagEquation (abstractAtlasEnergy A i) (qAt i t) (vAt i t) 1 := by
  obtain ⟨hqt,hvt⟩ := abstractUnitStateSlit A i (γ t) hi
  obtain ⟨hq,hv⟩ := (abstractAtlasCompleteFlowGlobalGeodesic A G z t).2 i hi
  have hSym := abstractAtlasMetricSymmetric A i _ _ hqt hvt
  have hUnit := abstractActualUnitHessianOne A G z i t hi
  have hRad := abstractAtlasRadialCurvatureAlongGeodesic A i (qAt i) (vAt i) t hqt hvt hq hv
  rw [abstractActualCurvatureFrameRegistration A G z E (fun k=>(hE k).1) i t hi] at hId
  have he (b : Fin (n-1)) : matrixAct (rAt i t) (eAt i b t)=eAt i b t := by
    let w := matrixAct (rAt i t) (eAt i b t)
    have hW : bilinear (hAt i t) (vAt i t) w=0 := by
      rw [←abstractActualCurvatureSelfAdjoint A G z i t hi,hRad]
      simp [bilinear]
    have hExp := actualNormalFrameReconstruction hn (hAt i t) (vAt i t) w (fun k=>eAt i k t)
      hSym hUnit hW hN hGram
    have hCoeff (k : Fin (n-1)) : bilinear (hAt i t) w (eAt i k t)=if k=b then 1 else 0 := by
      have h := congrFun (congrFun hId k) b
      simpa [abstractActualCurvatureFrameChart,w,Matrix.one_apply] using h
    change w = eAt i b t
    rw [hExp]
    simp_rw [hCoeff,ite_smul,one_smul,zero_smul]
    simp
  intro u hu
  have hExpand := actualNormalFrameReconstruction hn (hAt i t) (vAt i t) u (fun k=>eAt i k t)
    hSym hUnit hu hN hGram
  have hI : matrixAct (rAt i t) u=u := by
    rw [hExpand,actualMatrixActSum]
    simp_rw [he]
  have hL : 2*abstractAtlasEnergy A i (qAt i t) (vAt i t)=1 := by
    change 2*((A.norm i (qAt i t) (vAt i t))^2/2)=1
    rw [abstractAtlasUnitCoordinateNorm A i (γ t) hi];norm_num
  rw [hI,hL,one_mul,one_mul]

end
end HomogeneousRanders
