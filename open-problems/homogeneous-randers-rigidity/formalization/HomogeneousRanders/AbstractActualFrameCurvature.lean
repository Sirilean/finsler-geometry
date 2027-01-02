import HomogeneousRanders.AbstractActualParallelFrame
import HomogeneousRanders.AbstractActualUnitRicci
import HomogeneousRanders.ActualFrameTraceAlgebra
import HomogeneousRanders.ActualGeodesicTraceIndex

/-! The normal-frame curvature matrix of the original abstract atlas
is registered across actual overlapping charts. Its trace is the
intrinsic Ricci trace and its identity condition gives the original
normal flag equation, without an assumed scalar curvature. -/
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

theorem abstractActualUnitHessianOne (i : I) (t : ℝ) (hi : x t∈(A.chart i).source) :
    bilinear (hAt i t) (vAt i t) (vAt i t)=1 := by
  obtain ⟨hqt,hvt⟩ := abstractUnitStateSlit A i (γ t) hi
  rw [abstractAtlasEnergyHessianEuler A i (qAt i t) (vAt i t) (vAt i t) hqt hvt]
  have he : localMomentum (abstractAtlasEnergy A i) (qAt i t) (vAt i t) (vAt i t)=
      ∑ j,dY (abstractAtlasEnergy A i) (qAt i t) (vAt i t) j*(vAt i t) j := by
    unfold localMomentum
    rw [derivativeCoordinateExpansion]
    apply Finset.sum_congr rfl
    intro j _
    unfold dY
    ring
  rw [he,abstractAtlasEnergyEuler A i (qAt i t) (vAt i t) hqt hvt]
  change 2*((A.norm i (qAt i t) (vAt i t))^2/2)=1
  rw [abstractAtlasUnitCoordinateNorm A i (γ t) hi]
  norm_num

theorem actualNormalFrameReconstruction (hn : 1≤n)
    (B : Matrix (Fin n) (Fin n) ℝ) (v u : Vec (Fin n)) (e : Fin (n-1)→Vec (Fin n))
    (hB : B.transpose=B) (hv : bilinear B v v=1) (hu : bilinear B v u=0)
    (heN : ∀ j,bilinear B v (e j)=0)
    (he : ∀ i j,bilinear B (e i) (e j)=if i=j then 1 else 0) :
    u=∑ j,bilinear B u (e j) • e j := by
  cases n with
  | zero => omega
  | succ k =>
    let f : Fin (k+1) → Vec (Fin (k+1)) := Fin.snoc e v
    have hf : ∀ i j,bilinear B (f i) (f j)=if i=j then 1 else 0 := by
      intro i j
      refine Fin.lastCases ?_ (fun i=>?_) i <;> refine Fin.lastCases ?_ (fun j=>?_) j
      · simpa [f] using hv
      · simpa [f,Ne.symm (Fin.castSucc_ne_last j)] using heN j
      · rw [bilinearSymmetric B hB]; simpa [f] using heN i
      · simpa [f] using he i j
    have hre := actualFrameSynthesisReconstruction B f hf u
    have hsum : (∑ i,bilinear B (f i) u • f i)=
        (∑ i : Fin k,bilinear B (e i) u • e i)+bilinear B v u • v := by
      rw [Fin.sum_univ_castSucc]; simp [f]
    rw [hsum,hu,zero_smul,add_zero] at hre
    simpa [bilinearSymmetric B hB] using hre.symm

variable (E : Fin (n-1)→ℝ→AbstractManifoldTangent A)
  (hBase : ∀ (j : Fin (n-1)) (t : ℝ),abstractTangentBase A (E j t)=abstractUnitStateBase A (G.flow t z))
local notation "eAt" => (fun i j t=>abstractTangentCoordinateVelocity A i (E j t))

def abstractActualCurvatureFrameChart (i : I) (t : ℝ) : Matrix (Fin (n-1)) (Fin (n-1)) ℝ :=
  fun k l=>bilinear (hAt i t) (matrixAct (rAt i t) (eAt i l t)) (eAt i k t)

def abstractActualCurvatureFrame (t : ℝ) : Matrix (Fin (n-1)) (Fin (n-1)) ℝ :=
  abstractActualCurvatureFrameChart A G z E (Classical.choose (A.cover (x t))) t

include hBase in
theorem abstractActualCurvatureFrameChartIndependent
    (i j : I) (t : ℝ) (hi : x t∈(A.chart i).source) (hj : x t∈(A.chart j).source) :
    abstractActualCurvatureFrameChart A G z E i t=abstractActualCurvatureFrameChart A G z E j t := by
  ext k l
  let D := fderiv ℝ (abstractChartTransition A i j) (qAt i t)
  have he (k : Fin (n-1)) : eAt j k t=D (eAt i k t) := by
    have hb : abstractTangentBase A (E k t)=abstractUnitStateBase A (G.flow t z) := hBase k t
    have h := abstractTangentCoordinateTransition A (E k t) i j (by rw [hb]; exact hi) (by rw [hb]; exact hj)
    rw [hb] at h
    exact h
  have hq := (abstractUnitStateSlit A i (γ t) hi).1
  have hv := (abstractUnitStateSlit A i (γ t) hi).2
  have hj' : (A.chart i).symm (qAt i t)∈(A.chart j).source := by
    change (A.chart i).symm (A.chart i (x t))∈_
    rw [(A.chart i).left_inv hi];exact hj
  have hP := abstractStatePhaseTransition A i j (γ t) hi hj
  have hQ : qAt j t=abstractChartTransition A i j (qAt i t) := congrArg Prod.fst hP
  have hV : vAt j t=D (vAt i t) := congrArg Prod.snd hP
  have hR := abstractActualUnitCurvatureIntertwining A G (γ t) i j hi hj (eAt i l t)
  change bilinear (hAt i t) (matrixAct (rAt i t) (eAt i l t)) (eAt i k t)=
    bilinear (hAt j t) (matrixAct (rAt j t) (eAt j l t)) (eAt j k t)
  rw [he l,he k,hR]
  change bilinear (hAt i t) (matrixAct (rAt i t) (eAt i l t)) (eAt i k t)=
    bilinear (gMatrix (abstractAtlasEnergy A j) (abstractStatePosition A j (G.flow t z))
      (abstractStateVelocity A j (G.flow t z))) (D (matrixAct (rAt i t) (eAt i l t))) (D (eAt i k t))
  change abstractStatePosition A j (G.flow t z)=_ at hQ
  change abstractStateVelocity A j (G.flow t z)=_ at hV
  rw [hQ,hV]
  exact (abstractAtlasGramTransition A i j (qAt i t) (vAt i t)
    (matrixAct (rAt i t) (eAt i l t)) (eAt i k t) hq hj' hv).symm

include hBase in
theorem abstractActualCurvatureFrameRegistration
    (i : I) (t : ℝ) (hi : x t∈(A.chart i).source) :
    abstractActualCurvatureFrame A G z E t=abstractActualCurvatureFrameChart A G z E i t :=
  abstractActualCurvatureFrameChartIndependent A G z E hBase _ i t (Classical.choose_spec (A.cover _)) hi

include hBase in
theorem abstractActualCurvatureFrameTrace
    (hn : 1≤n) (t : ℝ) (i : I) (hi : x t∈(A.chart i).source)
    (hN : ∀ j,bilinear (hAt i t) (vAt i t) (eAt i j t)=0)
    (hGram : ∀ k l,bilinear (hAt i t) (eAt i k t) (eAt i l t)=if k=l then 1 else 0) :
    (∑ j,abstractActualCurvatureFrame A G z E t j j)=abstractActualStateRicci A (γ t) := by
  rw [abstractActualCurvatureFrameRegistration A G z E hBase i t hi,
    abstractActualStateRicciRegistration A G (γ t) i hi]
  obtain ⟨hqt,hvt⟩ := abstractUnitStateSlit A i (γ t) hi
  obtain ⟨hq,hv⟩ := (abstractAtlasCompleteFlowGlobalGeodesic A G z t).2 i hi
  exact actualNormalCurvatureTraceInFrame hn (hAt i t) (rAt i t) (vAt i t) (fun k=>eAt i k t)
    (abstractAtlasMetricSymmetric A i _ _ hqt hvt) (abstractActualUnitHessianOne A G z i t hi)
    hN hGram (abstractAtlasRadialCurvatureAlongGeodesic A i (qAt i) (vAt i) t hqt hvt hq hv)

end
end HomogeneousRanders
