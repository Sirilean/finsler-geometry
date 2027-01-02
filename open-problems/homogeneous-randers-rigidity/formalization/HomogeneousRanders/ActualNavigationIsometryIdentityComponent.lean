import HomogeneousRanders.ActualNavigationIsometryMatrixHomeomorph

/-! Read the identity component in the established pointwise topology
of the genuine Finsler isometry group. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Topology

theorem actualIsometryOnBasisMatrixOne {n : ℕ} (F : SphereMetric (Fin (n+1))) :
    actualIsometryOnBasisMatrix (1:ActualFinslerIsometryGroup F)=1 := by
  ext i j
  change localBasis j i=(1:Matrix (Fin (n+1)) (Fin (n+1)) ℝ) i j
  simp [localBasis,Matrix.one_apply]

theorem actualNavigationIsometryOnBasisMul {n : ℕ} (hn : 2≤n)
    (F : SphereMetric (Fin (n+1))) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (b : ℝ) (hA : Skew A) (hb : ConstantLength A b) (hb0 : 0≤b) (hb1 : b<1)
    (hNav : NavigationSupport F.F A) (D E : ActualFinslerIsometryGroup F) :
    actualIsometryOnBasisMatrix (D*E)=actualIsometryOnBasisMatrix D*actualIsometryOnBasisMatrix E := by
  ext i j
  let x : RoundSphereType n := ⟨localBasis j,actualCoordinateBasisSphere j⟩
  change (D.val (E.val x)).val i=_
  rw [(actualNavigationIsometryMatrixExact (by omega : 1<n) F A b hA hb hb0 hb1 hNav D).2 (E.val x),
    (actualNavigationIsometryMatrixExact (by omega : 1<n) F A b hA hb hb0 hb1 hNav E).2 x]
  change matrixAct (actualIsometryOnBasisMatrix D) (matrixAct (actualIsometryOnBasisMatrix E) (localBasis j)) i=_
  rw [←matrixActMulActual]
  simp [matrixAct,localBasis,mul_ite]

theorem actualHomeomorphConnectedComponent {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    e '' connectedComponent x=connectedComponent (e x) := by
  apply Set.Subset.antisymm
  · exact e.continuous.image_connectedComponent_subset x
  · intro y hy
    have hh : e.symm y∈connectedComponent (e.symm (e x)) :=
      e.symm.continuous.mapsTo_connectedComponent (e x) hy
    rw [e.symm_apply_apply] at hh
    exact ⟨e.symm y,hh,e.apply_symm_apply y⟩

theorem actualNavigationIsometryIdentityComponentMatrix {n : ℕ} (hn : 2≤n)
    (F : SphereMetric (Fin (n+1))) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (b : ℝ) (hA : Skew A) (hb : ConstantLength A b) (hb0 : 0≤b) (hb1 : b<1)
    (hNav : NavigationSupport F.F A) :
    letI := actualIsometryGroupTopology F
    actualIsometryOnBasisMatrix '' connectedComponent (1:ActualFinslerIsometryGroup F)=
      connectedComponentIn (actualWindCentralizerSet A) 1 := by
  letI := actualIsometryGroupTopology F
  let e := actualNavigationIsometryMatrixHomeomorph (by omega : 1<n) F A b hA hb hb0 hb1 hNav
  have hOne : (1:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)∈actualWindCentralizerSet A :=
    ⟨⟨by simp,by simp⟩,by simp⟩
  have heOne : e 1=(⟨1,hOne⟩ : actualWindCentralizerSet A) := by
    apply Subtype.ext
    exact actualIsometryOnBasisMatrixOne F
  have hfun : actualIsometryOnBasisMatrix (F:=F)=(Subtype.val : actualWindCentralizerSet A→_) ∘ e := by
    funext D
    rfl
  rw [hfun,Set.image_comp,actualHomeomorphConnectedComponent e,heOne]
  exact (connectedComponentIn_eq_image hOne).symm

theorem actualNavigationZeroIdentityComponent {n : ℕ} (hn : 2≤n)
    (F : SphereMetric (Fin (n+1))) (hNav : NavigationSupport F.F (0:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)) :
    letI := actualIsometryGroupTopology F
    actualIsometryOnBasisMatrix '' connectedComponent (1:ActualFinslerIsometryGroup F)=
      actualSOMatrixSet (n+1) := by
  letI := actualIsometryGroupTopology F
  have hS : Skew (0:Matrix (Fin (n+1)) (Fin (n+1)) ℝ) := by simp [Skew]
  have hL : ConstantLength (0:Matrix (Fin (n+1)) (Fin (n+1)) ℝ) 0 := by simp [ConstantLength]
  rw [actualNavigationIsometryIdentityComponentMatrix hn F 0 0 hS hL (by norm_num) (by norm_num) hNav,
    actualWindZeroIdentityComponent hn]

theorem actualNavigationNonzeroIdentityComponent {n : ℕ} (hn : 2≤n)
    (F : SphereMetric (Fin (n+1))) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (b : ℝ) (hA : Skew A) (hb : ConstantLength A b) (hb0 : 0<b) (hb1 : b<1)
    (hNav : NavigationSupport F.F A) :
    letI := actualIsometryGroupTopology F
    actualIsometryOnBasisMatrix '' connectedComponent (1:ActualFinslerIsometryGroup F)=
      actualWindCentralizerSet A := by
  letI := actualIsometryGroupTopology F
  rw [actualNavigationIsometryIdentityComponentMatrix hn F A b hA hb hb0.le hb1 hNav,
    actualWindNonzeroIdentityComponent A b hb0 hA hb]

end
end HomogeneousRanders
