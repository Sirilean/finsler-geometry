import HomogeneousRanders.AbstractActualFrameJacobiDeterminant
import HomogeneousRanders.ActualSineTraceCriterion

/-! Actual nonhomogeneous arbitrary-atlas trace inequality. The
common endpoint and absence of earlier conjugate points supply
the true endpoint-zero angular tensor. Its normal frame, Ricci
readout, evolution and determinant hypotheses were derived above. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff BigOperators Interval
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))
  (z : AbstractManifoldUnitState A)
local notation "γ" => (fun r=>G.flow r z)
local notation "x" => (fun r=>abstractUnitStateBase A (G.flow r z))

theorem abstractActualGeodesicTraceIndex (hn : 2≤n)
    (hEnd : ∀ y : AbstractManifoldUnitState A,
      abstractUnitStateBase A y=abstractUnitStateBase A z→
      abstractUnitStateBase A (G.flow Real.pi y)=x Real.pi)
    (hNC : ∀ t,0<t→t<Real.pi→¬AbstractAtlasConjugateAt A γ t) :
    let D := fun t=>((n-1:ℕ):ℝ)*Real.cos t^2-abstractActualStateRicci A (γ t)*Real.sin t^2
    (0≤∫ t in 0..Real.pi,D t) ∧
      ((∫ t in 0..Real.pi,D t)=0→
        ∀ t∈Ioo 0 Real.pi,∀ i,x t∈(A.chart i).source→
          FlagEquation (abstractAtlasEnergy A i) (abstractStatePosition A i (γ t))
            (abstractStateVelocity A i (γ t)) 1) := by
  obtain ⟨E,hE,hN,hGram⟩ := abstractActualNormalParallelFrame A G z (by omega) Real.pi Real.pi_pos.le
  obtain ⟨i,hi⟩ := A.cover (x 0)
  have hz0 : G.flow 0 z=z := G.initial _
  have hi' : abstractUnitStateBase A z∈(A.chart i).source := by
    change abstractUnitStateBase A (G.flow 0 z) ∈ (A.chart i).source at hi
    rwa [hz0] at hi
  let e := fun j=>abstractTangentCoordinateVelocity A i (E j 0)
  have hNe : ∀ j,bilinear (gMatrix (abstractAtlasEnergy A i) (abstractStatePosition A i z) (abstractStateVelocity A i z))
      (abstractStateVelocity A i z) (e j)=0 := by
    intro j
    have h := hN j 0 ⟨le_rfl,Real.pi_pos.le⟩
    rw [abstractAtlasGramInChart A i _ _ _ rfl ((hE j).1 0) hi,hz0] at h
    exact h
  have hExists : ∀ j,∃ J : ℝ→AbstractManifoldTangent A,
      AbstractAtlasNormalJacobi A γ J ∧ abstractNormalJacobiZeroAt A γ J 0 ∧
      deriv (fun r=>abstractTangentCoordinateVelocity A i (J r)) 0=e j ∧ abstractNormalJacobiZeroAt A γ J Real.pi :=
    fun j=>abstractActualAngularJacobiWithInitialAndEndpoint A G z i hi' (e j) (hNe j) Real.pi hEnd
  choose J hJ hZero hInit hTerminal using hExists
  let Y := abstractActualFrameY A G z E J
  let V := abstractActualFrameV A G z E J
  let R := abstractActualCurvatureFrame A G z E
  have hRate : ∀ t∈Icc 0 Real.pi,∀ a b,
      HasDerivAt (fun r=>Y r a b) (V t a b) t ∧
      HasDerivAt (fun r=>V r a b) ((-R t*Y t) a b) t :=
    fun t ht a b=>abstractActualFrameJacobiRates A G z E J hE hJ (by omega) hN hGram t ht a b
  have hY0 : Y 0=0 := by
    ext a b
    change abstractActualFrameY A G z E J 0 a b = (0:ℝ)
    rw [abstractActualFrameYRegistration A G z E J hE hJ i 0 hi a b]
    change bilinear _ (abstractTangentCoordinateVelocity A i (J b 0))
      (abstractTangentCoordinateVelocity A i (E a 0))=0
    rw [hZero b i hi]
    simp [bilinear]
  have hYP : Y Real.pi=0 := by
    obtain ⟨j,hj⟩ := A.cover (x Real.pi)
    ext a b
    change abstractActualFrameY A G z E J Real.pi a b = (0:ℝ)
    rw [abstractActualFrameYRegistration A G z E J hE hJ j Real.pi hj a b]
    change bilinear _ (abstractTangentCoordinateVelocity A j (J b Real.pi))
      (abstractTangentCoordinateVelocity A j (E a Real.pi))=0
    rw [hTerminal b j hj]
    simp [bilinear]
  have hV0 : V 0=1 := by
    change abstractActualFrameV A G z E J 0 = 1
    rw [abstractActualFrameVRegistration A G z E J hE hJ i 0 hi]
    ext a b
    unfold abstractActualFrameVChart abstractActualJacobiCovariantChart covariantFieldValue
    change bilinear _ (deriv (fun r=>abstractTangentCoordinateVelocity A i (J b r)) 0 +
      matrixAct _ (abstractTangentCoordinateVelocity A i (J b 0))) (abstractTangentCoordinateVelocity A i (E a 0)) = _
    have hz : abstractTangentCoordinateVelocity A i (J b 0) = 0 := hZero b i hi
    have hMatZero (C : Matrix (Fin n) (Fin n) ℝ) : matrixAct C (0:Vec (Fin n)) = 0 := Matrix.mulVec_zero C
    rw [hz,hMatZero,add_zero,hInit b]
    have h := hGram b a 0 ⟨le_rfl,Real.pi_pos.le⟩
    rw [abstractAtlasGramInChart A i _ _ _ ((hE b).1 0) ((hE a).1 0) hi] at h
    simpa [e,Matrix.one_apply,eq_comm] using h
  obtain ⟨hDet,hVP⟩ := abstractActualFrameJacobiNonsingular A G z E J hE hJ hGram hN (by omega)
    i hi hInit hZero hTerminal hNC
  refine ?_
  have hI := actualSineTraceInequality Y V R
    (fun t ht a b=>(hRate t ht a b).1)
    (fun t ht a b=>(hRate t ⟨ht.1.le,ht.2.le⟩ a b).2)
    (fun a b t ht=>(hRate t ht a b).2.continuousAt.continuousWithinAt)
    (abstractActualCurvatureFrameContinuousOn A G z E hE)
    (fun t _=>abstractActualCurvatureFrameSymmetric A G z E hE t)
    hY0 hYP (by rw [hV0,Matrix.det_one];norm_num) hVP hDet
  have hTrace : ∀ t∈Icc 0 Real.pi,(∑ j,R t j j)=abstractActualStateRicci A (γ t) := by
    intro t ht
    obtain ⟨j,hj⟩ := A.cover (x t)
    obtain ⟨hG,hN'⟩ := abstractActualFrameChartGramAndNormal A G z E hE hGram hN j t hj ht
    exact abstractActualCurvatureFrameTrace A G z E (fun k=>(hE k).1) (by omega) t j hj hN' hG
  let f := fun t=>((n-1:ℕ):ℝ)*Real.cos t^2-(∑ j,R t j j)*Real.sin t^2
  let d := fun t=>((n-1:ℕ):ℝ)*Real.cos t^2-abstractActualStateRicci A (γ t)*Real.sin t^2
  have hEq : (∫ t in 0..Real.pi,f t)=∫ t in 0..Real.pi,d t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le Real.pi_pos.le] at ht
    unfold f d
    rw [hTrace t ht]
  refine ⟨hEq ▸ hI.1,?_⟩
  intro hd t ht c hc
  have hId := hI.2 (hEq.trans hd) t ht
  obtain ⟨hG,hN'⟩ := abstractActualFrameChartGramAndNormal A G z E hE hGram hN c t hc ⟨ht.1.le,ht.2.le⟩
  exact abstractActualCurvatureFrameIdentityFlag A G z E hE (by omega) c t hc hN' hG hId

end
end HomogeneousRanders
