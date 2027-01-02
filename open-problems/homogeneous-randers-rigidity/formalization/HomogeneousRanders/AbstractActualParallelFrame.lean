import HomogeneousRanders.AbstractActualParallelTransportGlobal
import HomogeneousRanders.ActualNormalParallelFrame
import HomogeneousRanders.MetricPairingDerivative

/-! Actual metric parallel transport preserves the intrinsic Hessian
pairing on arbitrary charts. Starting one unit of time before the
required closed interval gives a genuine normal orthonormal frame
with full derivatives on its endpoints as well. -/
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

set_option linter.unusedSectionVars false in
theorem abstractAtlasSprayVerticalFDeriv (i : I) (q v w : Vec (Fin n))
    (hq : q∈(A.chart i).target) (hv : v≠0) :
    fderiv ℝ (spray (abstractAtlasEnergy A i) q) v w=
      matrixAct (sprayVerticalMatrix (abstractAtlasEnergy A i) q v) w := by
  have hs := ((abstractAtlasSpraySmooth A i q v hq hv).comp v
    (show ContDiffAt ℝ ∞ (fun u : Vec (Fin n)=>(q,u)) v by fun_prop)).differentiableAt (by simp)
  change DifferentiableAt ℝ (spray (abstractAtlasEnergy A i) q) v at hs
  funext k
  have h := (ContinuousLinearMap.proj k).hasFDerivAt.comp v hs.hasFDerivAt
  let L := abstractAtlasEnergy A i
  have he : fderiv ℝ (sprayComp L k q) v w = (fderiv ℝ (spray L q) v w) k :=
    congrArg (fun D : Vec (Fin n) →L[ℝ] ℝ => D w) h.fderiv
  rw [derivativeCoordinateExpansion (fderiv ℝ (sprayComp L k q) v) w] at he
  simpa only [L,matrixAct,sprayVerticalMatrix,dY,mul_comm] using he.symm

theorem abstractActualUnitTangentParallel (a b : ℝ) :
    AbstractActualParallelFieldOn A G z (fun t=>(G.flow t z).val) (Icc a b) := by
  refine ⟨fun t=>rfl,?_⟩
  intro t ht i hi
  obtain ⟨hq,hv⟩ := (abstractAtlasCompleteFlowGlobalGeodesic A G z t).2 i hi
  let qₜ : Vec (Fin n) := abstractStatePosition A i (G.flow t z)
  let vₜ : Vec (Fin n) := abstractStateVelocity A i (G.flow t z)
  obtain ⟨hqt,hvt⟩ := abstractUnitStateSlit A i (G.flow t z) hi
  have h : fderiv ℝ (spray (abstractAtlasEnergy A i) qₜ) vₜ vₜ =
      (2:ℝ) • spray (abstractAtlasEnergy A i) qₜ vₜ :=
    (abstractAtlasSprayVerticalFDeriv A i qₜ vₜ vₜ hqt hvt).trans
      (abstractAtlasSprayEuler A i qₜ vₜ hqt hvt)
  have hCoeff : abstractActualParallelCoefficient A G z i t
      (abstractTangentCoordinateVelocity A i (G.flow t z).val) =
      (-2:ℝ) • spray (abstractAtlasEnergy A i) qₜ vₜ := by
    change -(fderiv ℝ (spray (abstractAtlasEnergy A i) qₜ) vₜ vₜ) = _
    rw [h,neg_smul]
  change HasDerivWithinAt (fun r=>abstractStateVelocity A i (G.flow r z))
    (abstractActualParallelCoefficient A G z i t
      (abstractTangentCoordinateVelocity A i (G.flow t z).val)) (Icc a b) t
  rw [hCoeff]
  exact hv.hasDerivWithinAt

set_option linter.unusedSectionVars false in
theorem abstractActualParallelGramConstant (a b : ℝ)
    (J K : ℝ→AbstractManifoldTangent A)
    (hJ : AbstractActualParallelFieldOn A G z J (Icc a b))
    (hK : AbstractActualParallelFieldOn A G z K (Icc a b)) :
    ∀ t∈Icc a b,abstractAtlasGram A (γ t) (J t) (K t)=abstractAtlasGram A (γ a) (J a) (K a) := by
  let m := fun t=>abstractAtlasGram A (γ t) (J t) (K t)
  have hx := (abstractUnitStateBaseContinuous A).comp (abstractAtlasCompleteFlowContinuous A G z)
  have hLocal (i : I) (t : ℝ) (hi : x t∈(A.chart i).source) :
      (fun r=>abstractAtlasChartGram A i (γ r) (J r) (K r))=ᶠ[nhds t] m := by
    filter_upwards [hx.continuousAt.eventually ((A.chart i).open_source.mem_nhds hi)] with r hr
    exact (abstractAtlasGramInChart A i (γ r) (J r) (K r) (hJ.1 r) (hK.1 r) hr).symm
  have hc : ContinuousOn m (Icc a b) := by
    intro t ht
    obtain ⟨i,hi⟩ := A.cover (x t)
    let q := fun r=>abstractStatePosition A i (γ r)
    let v := fun r=>abstractStateVelocity A i (γ r)
    let w := fun r=>abstractTangentCoordinateVelocity A i (J r)
    let u := fun r=>abstractTangentCoordinateVelocity A i (K r)
    let H := fun r=>gMatrix (abstractAtlasEnergy A i) (q r) (v r)
    obtain ⟨hq,hv⟩ := (abstractAtlasCompleteFlowGlobalGeodesic A G z t).2 i hi
    obtain ⟨hqt,hvt⟩ := abstractUnitStateSlit A i (γ t) hi
    have hw : ContinuousWithinAt w (Icc a b) t := (hJ.2 t ht i hi).continuousWithinAt
    have hu : ContinuousWithinAt u (Icc a b) t := (hK.2 t ht i hi).continuousWithinAt
    have hC : ContinuousWithinAt (fun r=>bilinear (H r) (w r) (u r)) (Icc a b) t := by
      unfold bilinear ContinuousWithinAt
      apply tendsto_finset_sum
      intro k _
      apply tendsto_finset_sum
      intro l _
      have hEntry : ContinuousWithinAt (fun r=>H r k l) (Icc a b) t :=
        (chartMetricEntryAlongGeodesic (abstractAtlasEnergy A i) q v t k l hq hv
          (abstractAtlasEnergySmooth A i (q t) (v t) hqt hvt)).continuousAt.continuousWithinAt
      have hpK : Continuous (fun a : Vec (Fin n) => a k) := continuous_apply k
      have hpL : Continuous (fun a : Vec (Fin n) => a l) := continuous_apply l
      have hwk : ContinuousWithinAt (fun r=>w r k) (Icc a b) t :=
        hpK.continuousAt.comp_continuousWithinAt hw
      have hul : ContinuousWithinAt (fun r=>u r l) (Icc a b) t :=
        hpL.continuousAt.comp_continuousWithinAt hu
      exact (hEntry.mul hwk).mul hul
    have he : (fun r => bilinear (H r) (w r) (u r)) =ᶠ[nhdsWithin t (Icc a b)] m :=
      (hLocal i t hi).filter_mono nhdsWithin_le_nhds
    exact hC.congr_of_eventuallyEq_of_mem he.symm ht
  have hd : ∀ t∈Ioo a b,HasDerivAt m 0 t := by
    intro t ht
    obtain ⟨i,hi⟩ := A.cover (x t)
    let q := fun r=>abstractStatePosition A i (γ r)
    let v := fun r=>abstractStateVelocity A i (γ r)
    let w := fun r=>abstractTangentCoordinateVelocity A i (J r)
    let u := fun r=>abstractTangentCoordinateVelocity A i (K r)
    let L := abstractAtlasEnergy A i
    let H := fun r=>gMatrix L (q r) (v r)
    let N := sprayVerticalMatrix L (q t) (v t)
    obtain ⟨hq,hv⟩ := (abstractAtlasCompleteFlowGlobalGeodesic A G z t).2 i hi
    obtain ⟨hqt,hvt⟩ := abstractUnitStateSlit A i (γ t) hi
    have hw := abstractActualParallelTimeDerivative A G z a b J hJ t ht i hi
    have hu := abstractActualParallelTimeDerivative A G z a b K hK t ht i hi
    have hw' : HasDerivAt w (-matrixAct N (w t)) t := by
      simpa [w,q,v,L,N,abstractActualParallelCoefficient,abstractAtlasSprayVerticalFDeriv A i _ _ _ hqt hvt] using hw
    have hu' : HasDerivAt u (-matrixAct N (u t)) t := by
      simpa [u,q,v,L,N,abstractActualParallelCoefficient,abstractAtlasSprayVerticalFDeriv A i _ _ _ hqt hvt] using hu
    have hH : ∀ k l,HasDerivAt (fun r=>H r k l) ((N.transpose*H t+H t*N) k l) t := by
      intro k l
      have h := chartMetricEntryAlongGeodesic L q v t k l hq hv
        (abstractAtlasEnergySmooth A i (q t) (v t) hqt hvt)
      rw [←abstractAtlasMetricAlongGeodesic A i q v t hqt hvt hq hv] at h
      exact h
    exact (parallelMetricDerivativeZero H N w u t hH hw' hu').congr_of_eventuallyEq (hLocal i t hi).symm
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h|h
  · rw [←h]
  have hC := hc.mono (show Icc a t⊆Icc a b from fun r hr=>⟨hr.1,hr.2.trans ht.2⟩)
  have hD : DifferentiableOn ℝ m (Ioo a t) := fun r hr=>
    (hd r ⟨hr.1,hr.2.trans_le ht.2⟩).differentiableAt.differentiableWithinAt
  obtain ⟨r,hr,he⟩ := exists_deriv_eq_slope m h hC hD
  rw [(hd r ⟨hr.1,hr.2.trans_le ht.2⟩).deriv] at he
  have hz := (div_eq_zero_iff.mp he.symm).resolve_right (ne_of_gt (sub_pos.mpr h))
  exact sub_eq_zero.mp hz

theorem abstractActualNormalParallelFrame (hn : 1≤n) (T : ℝ) (hT : 0≤T) :
    ∃ E : Fin (n-1)→ℝ→AbstractManifoldTangent A,
      (∀ i,AbstractActualParallelFieldOn A G z (E i) (Icc (-1) (T+1))) ∧
      (∀ i t,t∈Icc 0 T→abstractAtlasGram A (γ t) (γ t).val (E i t)=0) ∧
      ∀ i j t,t∈Icc 0 T→abstractAtlasGram A (γ t) (E i t) (E j t)=if i=j then 1 else 0 := by
  obtain ⟨c,hc⟩ := A.cover (x (-1))
  let q := abstractStatePosition A c (γ (-1))
  let v := abstractStateVelocity A c (γ (-1))
  let H := gMatrix (abstractAtlasEnergy A c) q v
  obtain ⟨hq,hv⟩ := abstractUnitStateSlit A c (γ (-1)) hc
  obtain ⟨e⟩ := actualGNormalFrameExists H v (abstractAtlasMetricSymmetric A c q v hq hv)
    (fun w hw=>A.strongConvex c q v w hq hv hw) (n-1) (by omega)
  let w := fun i=>abstractTangentChartMap A c (⟨q,hq⟩,e.val i)
  have hw : ∀ i,abstractTangentBase A (w i)=x (-1) := by
    intro i
    change (A.chart c).symm q=x (-1)
    exact (A.chart c).left_inv hc
  have hExists : ∀ i,∃ E : ℝ→AbstractManifoldTangent A,E (-1)=w i ∧
    AbstractActualParallelFieldOn A G z E (Icc (-1) (T+1)) := fun i=>
      abstractActualParallelFiniteInterval A G z (-1) (T+1) (by linarith) (w i) (hw i)
  choose E hE0 hE using hExists
  have hPair (i j : Fin (n-1)) : abstractAtlasGram A (γ (-1)) (w i) (w j)=if i=j then 1 else 0 := by
    rw [abstractAtlasGramInChart A c _ _ _ (hw i) (hw j) hc]
    unfold abstractAtlasChartGram w
    rw [abstractTangentCoordinateVelocitySame,abstractTangentCoordinateVelocitySame]
    exact e.property.1 i j
  have hNormal (i : Fin (n-1)) : abstractAtlasGram A (γ (-1)) (γ (-1)).val (w i)=0 := by
    rw [abstractAtlasGramInChart A c _ _ _ rfl (hw i) hc]
    unfold abstractAtlasChartGram w
    rw [abstractTangentCoordinateVelocitySame]
    exact e.property.2 i
  refine ⟨E,hE,?_,?_⟩
  · intro i t ht
    have h := abstractActualParallelGramConstant A G z (-1) (T+1) (fun r=>(γ r).val) (E i)
      (abstractActualUnitTangentParallel A G z (-1) (T+1)) (hE i) t ⟨by linarith [ht.1],by linarith [ht.2]⟩
    rwa [hE0 i,hNormal i] at h
  · intro i j t ht
    have h := abstractActualParallelGramConstant A G z (-1) (T+1) (E i) (E j)
      (hE i) (hE j) t ⟨by linarith [ht.1],by linarith [ht.2]⟩
    rwa [hE0 i,hE0 j,hPair i j] at h

end
end HomogeneousRanders
