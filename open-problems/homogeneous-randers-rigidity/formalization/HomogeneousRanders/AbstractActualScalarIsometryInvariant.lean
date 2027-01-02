import HomogeneousRanders.AbstractActualIsometryCurvatureAction
import HomogeneousRanders.AbstractActualScalarCurvatureSmooth
import HomogeneousRanders.AbstractLocalCurvatureNaturality
import HomogeneousRanders.ActualRicciUnitChartInvariant
import HomogeneousRanders.AbstractActualFirstScalarTimeLocal

/-! The actual intrinsic scalar curvature of a general abstract
Finsler metric is invariant under its genuine smooth isometries.
The pointwise local curvature naturality follows from differentiating
the true spray and connection laws, and similarity preserves the trace.
No completeness is needed for the state-level invariant. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff BigOperators
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas n M I)
  (G : AbstractActualCompleteFlow (AbstractAtlasGeo A))

/-- Similarity invariance of the finite trace, with the actual chart
differential used to form the change-of-basis matrices. -/
private theorem localCurvatureTraceSimilarity
    (T : Vec (Fin n)→L[ℝ]Vec (Fin n))
    (R Q : Matrix (Fin n) (Fin n) ℝ)
    (hI : Function.Injective T)
    (hR : ∀ w,matrixAct Q (T w)=T (matrixAct R w)) :
    (∑ j,Q j j)=∑ j,R j j := by
  let e := LinearEquiv.ofBijective T.toLinearMap ⟨hI,(LinearMap.injective_iff_surjective).mp hI⟩
  let S := e.symm
  let U : Matrix (Fin n) (Fin n) ℝ := fun i j=>T (localBasis j) i
  let V : Matrix (Fin n) (Fin n) ℝ := fun i j=>S (localBasis j) i
  have hU : ∀ x, ambientAct U x = T x := actualMatrixFromLinearAction T.toLinearMap
  have hV : ∀ x, ambientAct V x = S x := actualMatrixFromLinearAction S.toLinearMap
  have hUV : U*V=1 := by
    apply actualMatrixEqualityFromAction
    intro w
    rw [matrixActMulActual,matrixActOne]
    change ambientAct U (ambientAct V w)=w
    rw [hU,hV]
    change e (e.symm w)=w
    exact e.apply_symm_apply w
  have hVU : V*U=1 := by
    apply actualMatrixEqualityFromAction
    intro w
    rw [matrixActMulActual,matrixActOne]
    change ambientAct V (ambientAct U w)=w
    rw [hV,hU]
    change e.symm (e w)=w
    exact e.symm_apply_apply w
  have hmat : Q*U=U*R := by
    apply actualMatrixEqualityFromAction
    intro w
    rw [matrixActMulActual,matrixActMulActual]
    change matrixAct Q (ambientAct U w)=ambientAct U (matrixAct R w)
    rw [hU,hU]
    exact hR w
  have hQ : Q=U*R*V := by
    calc
      Q=Q*1 := (Matrix.mul_one Q).symm
      _=Q*(U*V) := by rw [hUV]
      _=(Q*U)*V := (Matrix.mul_assoc Q U V).symm
      _=U*R*V := by rw [hmat]
  calc
    (∑ j,Q j j)=∑ j,(U*R*V) j j := by rw [hQ]
    _=∑ j,(V*(U*R)) j j := actualMatrixTraceCyclic (U*R) V
    _=∑ j,R j j := by rw [←Matrix.mul_assoc,hVU,Matrix.one_mul]

theorem abstractActualScalarIsometryInvariant
    (hn : 2≤n) (hK : AbstractAtlasScalarFlag A) (ψ : AbstractAtlasIsometry A)
    (z : AbstractManifoldUnitState A) :
    abstractActualStateScalar A (abstractAtlasUnitLift A ψ z)=abstractActualStateScalar A z := by
  have _ := hn
  have _ := hK
  let y := abstractAtlasUnitLift A ψ z
  let i := Classical.choose (A.cover (abstractUnitStateBase A z))
  let k := Classical.choose (A.cover (abstractUnitStateBase A y))
  have hi : abstractUnitStateBase A z∈(A.chart i).source :=
    Classical.choose_spec (A.cover (abstractUnitStateBase A z))
  have hk : abstractUnitStateBase A y∈(A.chart k).source :=
    Classical.choose_spec (A.cover (abstractUnitStateBase A y))
  have hk' : ψ.base (abstractUnitStateBase A z)∈(A.chart k).source := by
    change abstractUnitStateBase A (abstractAtlasUnitLift A ψ z)∈_ at hk
    rwa [abstractAtlasUnitLiftBase] at hk
  let q := abstractStatePosition A i z
  let v := abstractStateVelocity A i z
  let a := abstractIsometryCoordinateMap A ψ.base i k
  let T := fderiv ℝ a q
  obtain ⟨hqt,hvt⟩ := abstractUnitStateSlit A i z hi
  have ht : ψ.base ((A.chart i).symm q)∈(A.chart k).source := by
    change ψ.base ((A.chart i).symm (A.chart i (abstractUnitStateBase A z)))∈_
    rw [(A.chart i).left_inv hi]
    exact hk'
  have hcoords := abstractAtlasIsometryPhaseCoordinates A ψ z i k hi hk'
  have hQ : abstractStatePosition A k y=a q := congrArg Prod.fst hcoords
  have hV : abstractStateVelocity A k y=T v := congrArg Prod.snd hcoords
  have hI : Function.Injective T :=
    abstractIsometryCoordinateDerivativeInjective A ψ i k q hqt ht
  let R := curvatureMatrix (abstractAtlasEnergy A i) q v
  let Q := curvatureMatrix (abstractAtlasEnergy A k) (a q) (T v)
  have hR : ∀ w,matrixAct Q (T w)=T (matrixAct R w) := fun w=>
    abstractLocalIsometryCurvatureNaturality A ψ i k q v w hqt hvt ht
  change abstractAtlasScalarTrace A k (abstractStatePosition A k y) (abstractStateVelocity A k y)=
    abstractAtlasScalarTrace A i q v
  rw [hQ,hV]
  unfold abstractAtlasScalarTrace
  change (∑ j,Q j j)/((n:ℝ)-1)=(∑ j,R j j)/((n:ℝ)-1)
  rw [localCurvatureTraceSimilarity T R Q hI hR]

theorem abstractActualScalarIsometryFlowInvariant
    (hn : 2≤n) (hK : AbstractAtlasScalarFlag A) (ψ : AbstractAtlasIsometry A)
    (z : AbstractManifoldUnitState A) (t : ℝ) :
    abstractActualStateScalar A (G.flow t (abstractAtlasUnitLift A ψ z))=
      abstractActualStateScalar A (G.flow t z) := by
  rw [←abstractActualIsometryFlowEquivariant A G ψ z t]
  exact abstractActualScalarIsometryInvariant A hn hK ψ (G.flow t z)

theorem abstractActualScalarIsometryConjugateIff
    (hn : 2≤n) (hK : AbstractAtlasScalarFlag A) (ψ : AbstractAtlasIsometry A)
    (z : AbstractManifoldUnitState A) (T : ℝ) :
    AbstractAtlasConjugateAt A (fun r=>G.flow r (abstractAtlasUnitLift A ψ z)) T↔
      AbstractAtlasConjugateAt A (fun r=>G.flow r z) T := by
  let κ := fun t=>abstractActualStateScalar A (G.flow t z)
  have he : (fun t=>abstractActualStateScalar A (G.flow t (abstractAtlasUnitLift A ψ z)))=κ :=
    funext (abstractActualScalarIsometryFlowInvariant A G hn hK ψ z)
  have hκ := (abstractActualScalarAlongFlowSmooth A G hn hK z).continuous
  obtain ⟨θ,hθ0,hθ⟩ := scalarJacobiAngleGlobal κ hκ 0
  have hθ' : ∀ t,HasDerivAt θ (scalarJacobiAngleField
      (fun r=>abstractActualStateScalar A (G.flow r (abstractAtlasUnitLift A ψ z))) t (θ t)) t := by
    rw [he];exact hθ
  rw [abstractActualScalarAngleConjugateIff A G hn hK (abstractAtlasUnitLift A ψ z) θ hθ0 hθ' T,
    abstractActualScalarAngleConjugateIff A G hn hK z θ hθ0 hθ T]

theorem abstractActualScalarIsometryFirstConjugateIff
    (hn : 2≤n) (hK : AbstractAtlasScalarFlag A) (ψ : AbstractAtlasIsometry A)
    (z : AbstractManifoldUnitState A) (T : ℝ) :
    AbstractAtlasFirstConjugateAt A (fun r=>G.flow r (abstractAtlasUnitLift A ψ z)) T↔
      AbstractAtlasFirstConjugateAt A (fun r=>G.flow r z) T := by
  unfold AbstractAtlasFirstConjugateAt
  simp only [abstractActualScalarIsometryConjugateIff A G hn hK ψ z]

end
end HomogeneousRanders
