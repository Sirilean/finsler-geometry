import HomogeneousRanders.ActualQuaternionicCentralizerTransitive

/-! Correct coordinate scope of the manuscript's matrix
CW/centralizer theorem: the sphere is already in standard
normalized navigation coordinates. The older unqualified
CWCentralizerGoal for an arbitrary nonlinear pullback is not
used, since it incorrectly requires matrix transitivity in
arbitrary coordinates. Finite/free deck groups are a subclass
of these actual matrix isometric subgroups; the algebraic CW
equivalence itself requires no finiteness or freeness. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators
variable {n : ℕ}

def NormalizedNavigationCWCentralizerGoal : Prop :=
  ∀ n : ℕ,1<n→∀ F : SphereMetric (Fin (n+1)),
    ∀ A : CWMatrix n,∀ b : ℝ,
      Skew A→ConstantLength A b→0≤b→b<1→NavigationSupport F.F A→
      ∀ Γ : Set (CWMatrix n),MatrixSubgroup Γ→MatrixGroupIsometric F Γ→
        ((∀ U∈Γ,MatrixCW F U)↔CentralizerTransitive F Γ)

theorem actualNavigationZeroWind
    (F : SphereMetric (Fin (n+1))) (A : CWMatrix n)
    (hA : Skew A) (hb : ConstantLength A 0) (hNav : NavigationSupport F.F A) :
    A=0 ∧ ∀ x y,OnSphere x→Tangent x y→F.F x y=roundLength y := by
  have hzero (v : Vec (Fin (n+1))) : ambientAct A v=0 := by
    apply roundDotSelfZero
    rw [navigationWindLengthPairing A 0 hb];ring
  refine ⟨cwMatrixActExt A 0 (fun v=>by rw [hzero,cwMatrixActZero]),?_⟩
  intro x y hx hy
  have h := actualNavigationSpeedRoundShift F A hA hNav x y hx hy
  rw [hzero,smul_zero,sub_zero] at h
  exact h.symm

theorem actualRoundNormDistance
    (F : SphereMetric (Fin (n+1))) (hF : ∀ x y,OnSphere x→Tangent x y→F.F x y=roundLength y)
    (x y : Vec (Fin (n+1))) (hx : OnSphere x) (hy : OnSphere y) :
    forwardDistance F x y=forwardDistance (actualRoundSphereMetric (n+1)) x y := by
  let D := navigationLinearDiffeomorphism (LinearMap.id : Vec (Fin (n+1))→ₗ[ℝ]Vec (Fin (n+1))) (by simp)
  have hD : ActualMetricIsometryBetween (actualRoundSphereMetric (n+1)) F D := by
    intro z v hz hv
    have hrep : ∀ w,OnSphere w→D.f w=ambientAct (1:CWMatrix n) w := by
      intro w _
      change w=matrixAct (1:CWMatrix n) w
      rw [matrixActOne]
    rw [hrep z hz,actualSphereMatrixDerivative D 1 hrep z v hz hv]
    change F.F (matrixAct (1:CWMatrix n) z) (matrixAct (1:CWMatrix n) v)=roundLength v
    rw [matrixActOne,matrixActOne,hF z v hz hv]
  exact actualMetricBetweenForwardDistance _ _ D hD x y hx hy

theorem actualComplexCentralizerMatrixTransitive (J : CWMatrix n)
    (hJ : Skew J) (hJ2 : J*J= -1) (x y : Vec (Fin (n+1)))
    (hx : OnSphere x) (hy : OnSphere y) :
    ∃ U : CWMatrix n,Orthogonal U ∧ U*J=J*U ∧ ambientAct U x=y := by
  have hLen : ConstantLength J 1 := by
    unfold ConstantLength
    rw [show J.transpose= -J from hJ,neg_mul,hJ2,neg_neg,one_pow,one_smul]
  obtain ⟨R,hR,hRJ,hxy⟩ := actualNavigationOrthogonalCentralizerTransitive J 1 hJ hLen x y hx hy
  let U := actualLinearMatrix R
  refine ⟨U,actualLinearMatrixOrthogonal R hR,?_,?_⟩
  · apply cwMatrixActExt
    intro v
    change matrixAct (U * J) v = matrixAct (J * U) v
    rw [matrixActMulActual,matrixActMulActual]
    change ambientAct (actualLinearMatrix R) (ambientAct J v) = ambientAct J (ambientAct (actualLinearMatrix R) v)
    rw [actualLinearMatrixAction,actualLinearMatrixAction]
    exact hRJ v
  · rw [actualLinearMatrixAction]
    exact hxy

theorem actualNavigationWindCentralizerMatrixTransitive (A : CWMatrix n) (b : ℝ)
    (hA : Skew A) (hb : ConstantLength A b)
    (x y : Vec (Fin (n+1))) (hx : OnSphere x) (hy : OnSphere y) :
    ∃ U : CWMatrix n,Orthogonal U ∧ U*A=A*U ∧ ambientAct U x=y := by
  obtain ⟨R,hR,hRA,hxy⟩ := actualNavigationOrthogonalCentralizerTransitive A b hA hb x y hx hy
  let U := actualLinearMatrix R
  refine ⟨U,actualLinearMatrixOrthogonal R hR,?_,?_⟩
  · apply cwMatrixActExt
    intro v
    change matrixAct (U * A) v = matrixAct (A * U) v
    rw [matrixActMulActual,matrixActMulActual]
    change ambientAct (actualLinearMatrix R) (ambientAct A v) = ambientAct A (ambientAct (actualLinearMatrix R) v)
    rw [actualLinearMatrixAction,actualLinearMatrixAction]
    exact hRA v
  · rw [actualLinearMatrixAction]
    exact hxy

theorem actualRoundCWSpanCentralizer (hn : 1<n) (Γ : Set (CWMatrix n))
    (hΓ : MatrixSubgroup Γ)
    (hCW : ∀ U∈Γ,∃ s : ℝ,∀ x,OnSphere x→dot x (ambientAct U x)=s) :
    ∀ x y,OnSphere x→OnSphere y→∃ U : CWMatrix n,Orthogonal U ∧
      (∀ V∈Γ,U*V=V*U) ∧ ambientAct U x=y := by
  intro x y hx hy
  rcases actualRoundCWAlgebra n hn Γ hΓ hCW with hreal|hcomplex|hquat
  · obtain ⟨U,hU,_,hxy⟩ := actualNavigationWindCentralizerMatrixTransitive
      (0:CWMatrix n) 0 (by simp [Skew]) (by simp [ConstantLength]) x y hx hy
    refine ⟨U,hU,?_,hxy⟩
    intro V hV
    rcases hreal V hV with h|h <;> rw [h] <;> simp
  · obtain ⟨J,hJ,hJ2,hscalar⟩ := hcomplex
    obtain ⟨U,hU,hcomm,hxy⟩ := actualComplexCentralizerMatrixTransitive J hJ hJ2 x y hx hy
    refine ⟨U,hU,?_,hxy⟩
    intro V hV
    obtain ⟨a,b,hab,hrep⟩ := hscalar V hV
    rw [hrep,mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
      mul_one,one_mul,hcomm]
  · obtain ⟨J,K,hJ,hK,hJ2,hK2,hJK,hscalar⟩ := hquat
    obtain ⟨U,hU,hUJ,hUK,hxy⟩ := actualQuaternionicOrthogonalCentralizerTransitive J K hJ hK hJ2 hK2 hJK x y hx hy
    have hUJK : U*(J*K)=(J*K)*U := by
      calc
        U*(J*K)=(U*J)*K := by rw [mul_assoc]
        _=(J*U)*K := by rw [hUJ]
        _=J*(U*K) := by rw [mul_assoc]
        _=J*(K*U) := by rw [hUK]
        _=(J*K)*U := by rw [mul_assoc]
    refine ⟨U,hU,?_,hxy⟩
    intro V hV
    obtain ⟨a,b,c,d,hab,hrep⟩ := hscalar V hV
    rw [hrep]
    simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,hUJ,hUK,hUJK]

theorem actualNormalizedNavigationCWCentralizer : NormalizedNavigationCWCentralizerGoal := by
  intro n hn F A b hA hb hb0 hb1 hNav Γ hΓ hIso
  constructor
  · intro hCW x y hx hy
    by_cases hzero : b=0
    · have hb' : ConstantLength A 0 := by rwa [hzero] at hb
      have hF := (actualNavigationZeroWind F A hA hb' hNav).2
      have hroundCW (V : CWMatrix n) (hV : V∈Γ) :
          ∃ s : ℝ,∀ z,OnSphere z→dot z (ambientAct V z)=s := by
        obtain ⟨d,hd⟩ := hCW V hV
        refine ⟨Real.cos d,?_⟩
        intro z hz
        have hVz : OnSphere (ambientAct V z) :=
          (actualOrthogonalMatrixDot V (hΓ.2.1 V hV) z z).trans hz
        have h := hd z hz
        rw [actualRoundNormDistance F hF z (ambientAct V z) hz hVz,
          actualRoundForwardDistance (by omega : 1≤n) z (ambientAct V z) hz hVz] at h
        have hc := congrArg Real.cos h
        have hbnd := actualRoundUnitDotBounds z (ambientAct V z) hz hVz
        rwa [Real.cos_arccos hbnd.1 hbnd.2] at hc
      obtain ⟨U,hU,hcomm,hxy⟩ := actualRoundCWSpanCentralizer hn Γ hΓ hroundCW x y hx hy
      refine ⟨U,hU,hcomm,hxy,?_⟩
      intro z v hz hv
      have hUz : OnSphere (ambientAct U z) := (actualOrthogonalMatrixDot U hU z z).trans hz
      have hUv : Tangent (ambientAct U z) (ambientAct U v) :=
        (actualOrthogonalMatrixDot U hU z v).trans hv
      rw [hF _ _ hUz hUv,hF _ _ hz hv]
      unfold roundLength
      rw [actualOrthogonalMatrixDot U hU v v]
    · have hbpos : 0<b := lt_of_le_of_ne hb0 (Ne.symm hzero)
      obtain ⟨U,hU,hUA,hxy⟩ := actualNavigationWindCentralizerMatrixTransitive A b hA hb x y hx hy
      refine ⟨U,hU,?_,hxy,?_⟩
      · intro V hV
        obtain ⟨a,c,hu,hrep⟩ := actualNonzeroWindCW n hn F A b hA hb hbpos hb1 hNav Γ hΓ hIso hCW V hV
        rw [hrep,mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
          mul_one,one_mul,hUA]
      · intro z v hz hv
        let R := navigationWindLinear U
        have hRA (w : Vec (Fin (n+1))) : R (ambientAct A w)=ambientAct A (R w) := by
          change matrixAct U (matrixAct A w)=matrixAct A (matrixAct U w)
          rw [←matrixActMulActual,←matrixActMulActual,hUA]
        exact actualNavigationNormLinearInvariant F A hNav R (actualOrthogonalMatrixDot U hU) hRA z v hz hv
  · exact actualCentralizerTransitiveCW F Γ hΓ

end
end HomogeneousRanders
