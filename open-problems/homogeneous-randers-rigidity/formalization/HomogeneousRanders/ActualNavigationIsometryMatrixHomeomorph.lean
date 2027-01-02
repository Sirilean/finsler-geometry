import HomogeneousRanders.ActualWindIdentityComponentMatrices
import HomogeneousRanders.ActualSphereActionFiniteJetTopology
import HomogeneousRanders.ActualUniformShortJacobi

/-! The actual sphere isometry group, with its established
pointwise topology, is homeomorphic to the literal wind
centralizer of real orthogonal matrices. No hidden coordinate
choice or smooth-extension ambiguity remains. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Topology
open scoped ContDiff

def actualIsometryOnBasisMatrix {n : ℕ} {F : SphereMetric (Fin (n+1))}
    (D : ActualFinslerIsometryGroup F) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun i j=>(D.val ⟨localBasis j,actualCoordinateBasisSphere j⟩).val i

theorem actualIsometryOnBasisMatrixRegistration {n : ℕ}
    {F : SphereMetric (Fin (n+1))} (D : ActualFinslerIsometryGroup F)
    (φ : SphereDiffeomorphism (Fin (n+1))) (hφ : actualSpherePermutation φ=D.val) :
    actualIsometryOnBasisMatrix D=actualSphereImageMatrix φ := by
  ext i j
  change (D.val ⟨localBasis j,actualCoordinateBasisSphere j⟩).val i=φ.f (localBasis j) i
  rw [←hφ]
  rfl

theorem actualNavigationIsometryMatrixExact {n : ℕ} (hn : 1<n)
    (F : SphereMetric (Fin (n+1))) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (b : ℝ) (hA : Skew A) (hb : ConstantLength A b) (hb0 : 0≤b) (hb1 : b<1)
    (hNav : NavigationSupport F.F A) (D : ActualFinslerIsometryGroup F) :
    actualIsometryOnBasisMatrix D∈actualWindCentralizerSet A ∧
      ∀ x : RoundSphereType n,(D.val x).val=ambientAct (actualIsometryOnBasisMatrix D) x.val := by
  obtain ⟨φ,hφ,hφD⟩ := D.property
  obtain ⟨U,hU,hC,hrep⟩ := (actualNavigationFullIsometryCentralizer n hn F A b hA hb hb0 hb1 hNav φ).mp hφ
  have hM : actualIsometryOnBasisMatrix D=U := by
    ext i j
    have h := congrFun (hrep (localBasis j) (actualCoordinateBasisSphere j)) i
    change (D.val ⟨localBasis j,actualCoordinateBasisSphere j⟩).val i=U i j
    rw [←hφD]
    change φ.f (localBasis j) i=U i j
    simpa [ambientAct,localBasis,mul_ite] using h
  rw [hM]
  refine ⟨⟨hU,hC⟩,?_⟩
  intro x
  rw [←hφD]
  exact hrep x.val x.property

theorem actualIsometryOnBasisMatrixContinuous {n : ℕ} {F : SphereMetric (Fin (n+1))} :
    letI := actualIsometryGroupTopology F
    Continuous (actualIsometryOnBasisMatrix (F:=F)) := by
  letI := actualIsometryGroupTopology F
  let H := actualIsometryGroupValueHomeomorph F
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_apply i).comp (continuous_subtype_val.comp
    ((continuous_apply (⟨localBasis j,actualCoordinateBasisSphere j⟩ : RoundSphereType n)).comp
      (continuous_subtype_val.comp H.continuous)))

def actualNavigationIsometryMatrixHomeomorph {n : ℕ} (hn : 1<n)
    (F : SphereMetric (Fin (n+1))) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (b : ℝ) (hA : Skew A) (hb : ConstantLength A b) (hb0 : 0≤b) (hb1 : b<1)
    (hNav : NavigationSupport F.F A) :
    @Homeomorph (ActualFinslerIsometryGroup F) (actualWindCentralizerSet A)
      (actualIsometryGroupTopology F) inferInstance := by
  letI := actualIsometryGroupTopology F
  let P := actualUnitFlowFamily F (actualRoundSphereAtlas n)
  letI := actualIsometryGroup_compact hn P (actualArbitrarySphereUniformShortNonconjugate F)
  let f := fun D : ActualFinslerIsometryGroup F=>
    (⟨actualIsometryOnBasisMatrix D,
      (actualNavigationIsometryMatrixExact hn F A b hA hb hb0 hb1 hNav D).1⟩ :
      actualWindCentralizerSet A)
  have hf : Continuous f := actualIsometryOnBasisMatrixContinuous.subtype_mk _
  have hi : Function.Injective f := by
    intro D E he
    apply actualFinslerIsometryGroup_effective F D E
    intro x
    apply Subtype.ext
    rw [(actualNavigationIsometryMatrixExact hn F A b hA hb hb0 hb1 hNav D).2 x,
      (actualNavigationIsometryMatrixExact hn F A b hA hb hb0 hb1 hNav E).2 x,
      show actualIsometryOnBasisMatrix D=actualIsometryOnBasisMatrix E from congrArg Subtype.val he]
  have hSurj : Function.Surjective f := by
    intro U
    let R := navigationWindLinear U.val
    let φ := navigationLinearDiffeomorphism R (actualOrthogonalMatrixDot U.val U.property.1)
    have hφ : MetricIsometry F φ :=
      (actualNavigationFullIsometryCentralizer n hn F A b hA hb hb0 hb1 hNav φ).mpr
        ⟨U.val,U.property.1,U.property.2,fun x hx=>rfl⟩
    let D : ActualFinslerIsometryGroup F := ⟨actualSpherePermutation φ,φ,hφ,rfl⟩
    refine ⟨D,Subtype.ext ?_⟩
    ext i j
    change φ.f (localBasis j) i=U.val i j
    change matrixAct U.val (localBasis j) i=U.val i j
    simp [matrixAct,localBasis,mul_ite]
  exact (show Continuous (Equiv.ofBijective f ⟨hi,hSurj⟩) from hf).homeoOfEquivCompactToT2

theorem actualNavigationIsometryMatrixHomeomorphValue {n : ℕ} (hn : 1<n)
    (F : SphereMetric (Fin (n+1))) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (b : ℝ) (hA : Skew A) (hb : ConstantLength A b) (hb0 : 0≤b) (hb1 : b<1)
    (hNav : NavigationSupport F.F A) (D : ActualFinslerIsometryGroup F) :
    (actualNavigationIsometryMatrixHomeomorph hn F A b hA hb hb0 hb1 hNav D).val=
      actualIsometryOnBasisMatrix D := rfl

end
end HomogeneousRanders
