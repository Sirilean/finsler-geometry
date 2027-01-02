import HomogeneousRanders.AbstractActualPositiveScalarConjugacy
import HomogeneousRanders.ActualRicciUnitChartInvariant

/-! The abstract original atlas curvature trace is genuinely
coordinate-independent without any scalar flag hypothesis.
Normal variations realize every initial normal vector, the
radial Jacobi operator is zero, and the true chart differential
intertwines the complete operators. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped BigOperators ContDiff
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))

include G in
theorem abstractActualUnitCurvatureIntertwining
    (z : AbstractManifoldUnitState A) (i k : I)
    (hi : abstractUnitStateBase A z∈(A.chart i).source)
    (hk : abstractUnitStateBase A z∈(A.chart k).source) :
    let q := abstractStatePosition A i z
    let v := abstractStateVelocity A i z
    let Q := abstractStatePosition A k z
    let V := abstractStateVelocity A k z
    let T := fderiv ℝ (abstractChartTransition A i k) q
    ∀ w,matrixAct (curvatureMatrix (abstractAtlasEnergy A k) Q V) (T w)=
      T (matrixAct (curvatureMatrix (abstractAtlasEnergy A i) q v) w) := by
  let q := abstractStatePosition A i z
  let v := abstractStateVelocity A i z
  let Q := abstractStatePosition A k z
  let V := abstractStateVelocity A k z
  let T := fderiv ℝ (abstractChartTransition A i k) q
  let H := gMatrix (abstractAtlasEnergy A i) q v
  let Ri := curvatureMatrix (abstractAtlasEnergy A i) q v
  let Rk := curvatureMatrix (abstractAtlasEnergy A k) Q V
  let γ := fun t=>G.flow t z
  have hγ := abstractAtlasCompleteFlowGlobalGeodesic A G z
  have hz : γ 0=z := G.initial _
  have hi0 : abstractUnitStateBase A (γ 0)∈(A.chart i).source := hz.symm ▸ hi
  have hk0 : abstractUnitStateBase A (γ 0)∈(A.chart k).source := hz.symm ▸ hk
  have hTV : T v=V := (congrArg Prod.snd (abstractStatePhaseTransition A i k z hi hk)).symm
  obtain ⟨hqi,hvi⟩ := abstractUnitStateSlit A i z hi
  have hRad (j : I) (hj : abstractUnitStateBase A z∈(A.chart j).source) :
      matrixAct (curvatureMatrix (abstractAtlasEnergy A j)
        (abstractStatePosition A j z) (abstractStateVelocity A j z))
        (abstractStateVelocity A j z)=0 := by
    have h0 : abstractUnitStateBase A (γ 0)∈(A.chart j).source := hz.symm ▸ hj
    obtain ⟨hq,hv⟩ := (hγ 0).2 j h0
    obtain ⟨hslit,hnz⟩ := abstractUnitStateSlit A j (γ 0) h0
    have h := abstractAtlasRadialCurvatureAlongGeodesic A j
      (fun t=>abstractStatePosition A j (γ t)) (fun t=>abstractStateVelocity A j (γ t))
      0 hslit hnz hq hv
    change matrixAct (curvatureMatrix (abstractAtlasEnergy A j)
      (abstractStatePosition A j (γ 0)) (abstractStateVelocity A j (γ 0)))
      (abstractStateVelocity A j (γ 0))=0 at h
    rwa [hz] at h
  have hRi : matrixAct Ri v=0 := hRad i hi
  have hRk : matrixAct Rk V=0 := hRad k hk
  have hN : ∀ w,bilinear H v w=0→matrixAct Rk (T w)=T (matrixAct Ri w) := by
    intro w hw
    obtain ⟨J,hJ,hJ0⟩ := abstractActualBaseNormalJacobiExists A G z i hi w hw
    have hR := abstractCrossChartJacobiCurvatureAction A γ J hγ hJ i k 0 hi0 hk0
    dsimp only at hR
    have hJi : abstractTangentBase A (J 0)∈(A.chart i).source := by
      rw [hJ.1 0]
      exact hi0
    have hJk : abstractTangentBase A (J 0)∈(A.chart k).source := by
      rw [hJ.1 0]
      exact hk0
    have htr0 := abstractTangentCoordinateTransition A (J 0) i k hJi hJk
    rw [hJ.1 0] at htr0
    change abstractTangentCoordinateVelocity A k (J 0)=
      fderiv ℝ (abstractChartTransition A i k) (abstractStatePosition A i (γ 0))
        (abstractTangentCoordinateVelocity A i (J 0)) at htr0
    rw [hz,hJ0] at htr0
    have htr : abstractTangentCoordinateVelocity A k (J 0)=T w := htr0
    rw [hz,hJ0,htr] at hR
    exact hR
  have hpos : 0<bilinear H v v := A.strongConvex i q v v hqi hvi hvi
  change ∀ w : Vec (Fin n),matrixAct Rk (T w)=T (matrixAct Ri w)
  intro w
  let a := bilinear H v w/bilinear H v v
  let u := w-a • v
  have hu : bilinear H v u=0 := by
    have h := bilinearAddSecond H v u (a • v)
    rw [show u+a • v=w by unfold u;abel,bilinearSmulSecondActual] at h
    unfold a at h
    field_simp [hpos.ne'] at h
    linarith
  have he : w=u+a • v := by unfold u;abel
  calc
    matrixAct Rk (T w) = matrixAct Rk (T u) := by
      rw [he,map_add,map_smul,hTV,matrixActAddActual,matrixActSmulVector,hRk,smul_zero,add_zero]
    _ = T (matrixAct Ri u) := hN u hu
    _ = T (matrixAct Ri w) := by
      rw [he,matrixActAddActual,matrixActSmulVector,hRi,smul_zero,add_zero]

include G in
theorem abstractActualUnitRicciChartInvariant
    (z : AbstractManifoldUnitState A) (i k : I)
    (hi : abstractUnitStateBase A z∈(A.chart i).source)
    (hk : abstractUnitStateBase A z∈(A.chart k).source) :
    RicciTrace (abstractAtlasEnergy A i) (abstractStatePosition A i z) (abstractStateVelocity A i z)=
      RicciTrace (abstractAtlasEnergy A k) (abstractStatePosition A k z) (abstractStateVelocity A k z) := by
  let q := abstractStatePosition A i z
  let T := fderiv ℝ (abstractChartTransition A i k) q
  have hq := (abstractUnitStateSlit A i z hi).1
  have hj : (A.chart i).symm q∈(A.chart k).source := by
    change (A.chart i).symm (A.chart i (abstractUnitStateBase A z))∈_
    rw [(A.chart i).left_inv hi];exact hk
  have hI := abstractChartTransitionDerivativeInjective A i k q hq hj
  let e := LinearEquiv.ofBijective T.toLinearMap ⟨hI,(LinearMap.injective_iff_surjective).mp hI⟩
  let S := e.symm
  let U : Matrix (Fin n) (Fin n) ℝ := fun i j=>T (localBasis j) i
  let V : Matrix (Fin n) (Fin n) ℝ := fun i j=>S (localBasis j) i
  let R := curvatureMatrix (abstractAtlasEnergy A i) q (abstractStateVelocity A i z)
  let Q := curvatureMatrix (abstractAtlasEnergy A k) (abstractStatePosition A k z) (abstractStateVelocity A k z)
  have hUAct (w : Vec (Fin n)) : ambientAct U w=T w :=
    actualMatrixFromLinearAction T.toLinearMap w
  have hVAct (w : Vec (Fin n)) : ambientAct V w=S w :=
    actualMatrixFromLinearAction S.toLinearMap w
  have hUV : U*V=1 := by
    apply actualMatrixEqualityFromAction
    intro w
    rw [matrixActMulActual,matrixActOne]
    change ambientAct U (ambientAct V w)=w
    simp only [hUAct,hVAct]
    exact e.apply_symm_apply w
  have hVU : V*U=1 := by
    apply actualMatrixEqualityFromAction
    intro w
    rw [matrixActMulActual,matrixActOne]
    change ambientAct V (ambientAct U w)=w
    simp only [hVAct,hUAct]
    exact e.symm_apply_apply w
  have hR : Q*U=U*R := by
    apply actualMatrixEqualityFromAction
    intro w
    rw [matrixActMulActual,matrixActMulActual]
    change matrixAct Q (ambientAct U w)=ambientAct U (matrixAct R w)
    simp only [hUAct]
    exact abstractActualUnitCurvatureIntertwining A G z i k hi hk w
  have hQ : Q=U*R*V := by rw [←hR,Matrix.mul_assoc,hUV,Matrix.mul_one]
  change (∑ j,R j j)=∑ j,Q j j
  calc
    (∑ j,R j j) = ∑ j,(R*(V*U)) j j := by rw [hVU,Matrix.mul_one]
    _ = ∑ j,((R*V)*U) j j := by rw [Matrix.mul_assoc]
    _ = ∑ j,(U*(R*V)) j j := actualMatrixTraceCyclic (R*V) U
    _ = ∑ j,Q j j := by rw [←Matrix.mul_assoc,←hQ]

def abstractActualStateRicci (z : AbstractManifoldUnitState A) : ℝ :=
  let i := Classical.choose (A.cover (abstractUnitStateBase A z))
  RicciTrace (abstractAtlasEnergy A i) (abstractStatePosition A i z) (abstractStateVelocity A i z)

include G in
theorem abstractActualStateRicciRegistration
    (z : AbstractManifoldUnitState A) (i : I)
    (hi : abstractUnitStateBase A z∈(A.chart i).source) :
    abstractActualStateRicci A z=
      RicciTrace (abstractAtlasEnergy A i) (abstractStatePosition A i z) (abstractStateVelocity A i z) :=
  abstractActualUnitRicciChartInvariant A G z _ i (Classical.choose_spec (A.cover _)) hi

include G in
theorem abstractActualStateRicciContinuous : Continuous (abstractActualStateRicci A) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨i,hi⟩ := A.cover (abstractUnitStateBase A z)
  let R := fun p : AbstractChartPhase n=>RicciTrace (abstractAtlasEnergy A i) p.1 p.2
  obtain ⟨hq,hv⟩ := abstractUnitStateSlit A i z hi
  have hR : ContinuousAt R (abstractStatePhaseCoordinates A i z) := by
    unfold R RicciTrace
    have hSmooth : ContDiffAt ℝ ∞
        (fun p : AbstractChartPhase n=>∑ j : Fin n,
          curvatureMatrix (abstractAtlasEnergy A i) p.1 p.2 j j)
        (abstractStatePhaseCoordinates A i z) :=
      ContDiffAt.sum (s:=Finset.univ)
        (fun j _=>abstractAtlasCurvatureEntriesSmooth A i _ _ hq hv j j)
    exact hSmooth.continuousAt
  have hC := hR.comp (abstractStatePhaseCoordinatesContinuousAt A i z hi)
  apply hC.congr_of_eventuallyEq
  filter_upwards [(abstractUnitStateBaseContinuous A).continuousAt.eventually ((A.chart i).open_source.mem_nhds hi)] with w hw
  exact abstractActualStateRicciRegistration A G w i hw

end
end HomogeneousRanders
