import HomogeneousRanders.ActualNormalCurvatureChartInvariant
import HomogeneousRanders.ActualQuaternionicNavigationMatrix
import HomogeneousRanders.QuotientGoals

/-! The entire original curvature operator, on an actual unit
geodesic, is intertwined by the true differential of each
chart transition. This proves trace invariance without assuming
scalar flag curvature. The radial kernel is handled separately
from the actual normal Jacobi fields. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped BigOperators ContDiff

theorem actualMatrixEqualityFromAction {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ v,matrixAct A v=matrixAct B v) : A=B := by
  ext i j
  have he := congrFun (h (localBasis j)) i
  simpa [matrixAct,localBasis,mul_ite,Finset.sum_ite_eq'] using he

theorem actualMatrixTraceCyclic {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (∑ i,(A*B) i i)=∑ i,(B*A) i i := by
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem actualUnitCurvatureIntertwining {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n)
    (γ : ℝ→Vec ι) (hγ : UnitGeodesic n F γ)
    (C D : SphereChart ι n) (hC : γ 0∈C.X '' C.U) (hD : γ 0∈D.X '' D.U) :
    let q := fun t=>C.Y (γ t)
    let Q := fun t=>D.Y (γ t)
    let v := deriv q
    let V := deriv Q
    let T := fderiv ℝ (sphereChartTransition C D) (q 0)
    ∀ u,matrixAct (curvatureMatrix (chartEnergy F D) (Q 0) (V 0)) (T u)=
      T (matrixAct (curvatureMatrix (chartEnergy F C) (q 0) (v 0)) u) := by
  let q := fun t=>C.Y (γ t)
  let Q := fun t=>D.Y (γ t)
  let v := deriv q
  let V := deriv Q
  let T := fderiv ℝ (sphereChartTransition C D) (q 0)
  let G := gMatrix (chartEnergy F C) (q 0) (v 0)
  let RC := curvatureMatrix (chartEnergy F C) (q 0) (v 0)
  let RD := curvatureMatrix (chartEnergy F D) (Q 0) (V 0)
  obtain ⟨hq,hqs,hqV,hvn⟩ := geodesicChartVelocity F C γ hγ 0 hC
  obtain ⟨hQ,hQs,hQV,hVn⟩ := geodesicChartVelocity F D γ hγ 0 hD
  have hx : C.X (q 0)=γ 0 := C.rightInverse _ hC
  have hX : D.X (Q 0)=γ 0 := D.rightInverse _ hD
  have hT : ∀ u,fderiv ℝ D.X (Q 0) (T u)=fderiv ℝ C.X (q 0) u := by
    intro u
    have h := actualChartTransitionTangentLift C D (q 0) u hq (by rwa [hx])
    change fderiv ℝ D.X (sphereChartTransition C D (q 0)) (T u)=_
      at h
    rw [show sphereChartTransition C D (q 0)=Q 0 by unfold sphereChartTransition Q;rw [hx]] at h
    exact h
  have hTV : T (v 0)=V 0 := by
    apply chartTangentInjective D (Q 0) hQ
    rw [hT,hqV,hQV]
  have hqd : HasDerivAt q (v 0) 0 := (hqs.differentiableAt (by simp)).hasDerivAt
  have hQd : HasDerivAt Q (V 0) 0 := (hQs.differentiableAt (by simp)).hasDerivAt
  have hvd : HasDerivAt v ((-2:ℝ) • spray (chartEnergy F C) (q 0) (v 0)) 0 := by
    have hd : ContDiffAt ℝ ∞ v 0 := (hqs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
    have he : deriv v 0 = (-2:ℝ) • spray (chartEnergy F C) (q 0) (v 0) := hγ.2.2 C 0 hC
    rw [←he]
    exact (hd.differentiableAt (by simp)).hasDerivAt
  have hVd : HasDerivAt V ((-2:ℝ) • spray (chartEnergy F D) (Q 0) (V 0)) 0 := by
    have hd : ContDiffAt ℝ ∞ V 0 := (hQs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
    have he : deriv V 0 = (-2:ℝ) • spray (chartEnergy F D) (Q 0) (V 0) := hγ.2.2 D 0 hD
    rw [←he]
    exact (hd.differentiableAt (by simp)).hasDerivAt
  have hradC : matrixAct RC (v 0)=0 := actualCanonicalRadialCurvatureAlongGeodesic F C q v 0 hq hvn hqd hvd
  have hradD : matrixAct RD (V 0)=0 := actualCanonicalRadialCurvatureAlongGeodesic F D Q V 0 hQ hVn hQd hVd
  have hnorm : ∀ u,bilinear G (v 0) u=0→matrixAct RD (T u)=T (matrixAct RC u) := by
    intro u hu
    let w := fderiv ℝ C.X (q 0) u
    have hw : Tangent (γ 0) w := hx ▸ C.tangentImage _ hq u
    have hN : fibreHessian F.F (γ 0) (deriv γ 0) (deriv γ 0) w=0 := by
      have h := actualChartBilinearHessian F C (q 0) (v 0) (v 0) u hq hvn
      rw [hx,hqV] at h
      have hG := actualChartMetricSymmetric F C (q 0) (v 0) hq hvn
      rw [bilinearSymmetric _ hG] at h
      exact h.symm.trans hu
    obtain ⟨J,hJ,hJ0⟩ := actualNormalJacobiWithInitialValue F hAtlas γ hγ w hw hN
    have hR := actualCrossChartJacobiCurvatureAction F C D γ J hγ hJ 0 hC hD
    have hJt := actualCrossChartJacobiVector F C D γ J hJ 0 hC hD
    dsimp only at hR
    rw [hJ0] at hR hJt
    have hj : fderiv ℝ C.Y (γ 0) w=u := by
      unfold w
      rw [←hx,chartDifferentialLeftInverse C _ _ hq]
    rw [hj] at hJt
    change T u=fderiv ℝ D.Y (γ 0) w at hJt
    rw [hj,←hJt] at hR
    exact hR
  have hpos : 0<bilinear G (v 0) (v 0) := actualChartMatrixPositive F C (q 0) (v 0) (v 0) hq hvn hvn
  change ∀ u, matrixAct RD (T u) = T (matrixAct RC u)
  intro u
  let a := bilinear G (v 0) u/bilinear G (v 0) (v 0)
  let z := u-a • v 0
  have hz : bilinear G (v 0) z=0 := by
    have h := bilinearAddSecond G (v 0) z (a • v 0)
    rw [show z+a • v 0=u by unfold z;abel,bilinearSmulSecondActual] at h
    unfold a at h
    field_simp [hpos.ne'] at h
    linarith
  have he : u=z+a • v 0 := by unfold z;abel
  rw [he,map_add,map_smul,hTV,matrixActAddActual,matrixActSmulVector,hradD,smul_zero,add_zero,
    matrixActAddActual,matrixActSmulVector,hradC,smul_zero,add_zero]
  exact hnorm z hz

theorem actualUnitRicciTraceInvariant {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n)
    (γ : ℝ→Vec ι) (hγ : UnitGeodesic n F γ)
    (C D : SphereChart ι n) (hC : γ 0∈C.X '' C.U) (hD : γ 0∈D.X '' D.U) :
    RicciTrace (chartEnergy F C) (C.Y (γ 0)) (deriv (fun t=>C.Y (γ t)) 0)=
    RicciTrace (chartEnergy F D) (D.Y (γ 0)) (deriv (fun t=>D.Y (γ t)) 0) := by
  let q := C.Y (γ 0)
  let r := D.Y (γ 0)
  let T := fderiv ℝ (sphereChartTransition C D) q
  let S := fderiv ℝ (sphereChartTransition D C) r
  let A : Matrix (Fin n) (Fin n) ℝ:=fun i j=>T (localBasis j) i
  let B : Matrix (Fin n) (Fin n) ℝ:=fun i j=>S (localBasis j) i
  let RC := curvatureMatrix (chartEnergy F C) q (deriv (fun t=>C.Y (γ t)) 0)
  let RD := curvatureMatrix (chartEnergy F D) r (deriv (fun t=>D.Y (γ t)) 0)
  have hq : q∈C.U := chartInverseInDomain C _ hC
  have hr : r∈D.U := chartInverseInDomain D _ hD
  have hx : C.X q=γ 0 := C.rightInverse _ hC
  have hy : D.X r=γ 0 := D.rightInverse _ hD
  have hT : ∀ u,fderiv ℝ D.X r (T u)=fderiv ℝ C.X q u := by
    intro u
    have h := actualChartTransitionTangentLift C D q u hq (by rwa [hx])
    change fderiv ℝ D.X (sphereChartTransition C D q) (T u)=_ at h
    rwa [show sphereChartTransition C D q=r by unfold sphereChartTransition r;rw [hx]] at h
  have hS : ∀ u,fderiv ℝ C.X q (S u)=fderiv ℝ D.X r u := by
    intro u
    have h := actualChartTransitionTangentLift D C r u hr (by rwa [hy])
    change fderiv ℝ C.X (sphereChartTransition D C r) (S u)=_ at h
    rwa [show sphereChartTransition D C r=q by unfold sphereChartTransition q;rw [hy]] at h
  have hA : ∀ x, ambientAct A x = T x := actualMatrixFromLinearAction T.toLinearMap
  have hB : ∀ x, ambientAct B x = S x := actualMatrixFromLinearAction S.toLinearMap
  have hAB : A*B=1 := by
    apply actualMatrixEqualityFromAction
    intro u
    rw [matrixActMulActual,matrixActOne]
    change ambientAct A (ambientAct B u)=u
    rw [hA,hB]
    apply chartTangentInjective D r hr
    rw [hT,hS]
  have hBA : B*A=1 := by
    apply actualMatrixEqualityFromAction
    intro u
    rw [matrixActMulActual,matrixActOne]
    change ambientAct B (ambientAct A u)=u
    rw [hB,hA]
    apply chartTangentInjective C q hq
    rw [hS,hT]
  have hR : RD*A=A*RC := by
    apply actualMatrixEqualityFromAction
    intro u
    rw [matrixActMulActual,matrixActMulActual]
    change matrixAct RD (ambientAct A u)=ambientAct A (matrixAct RC u)
    rw [hA,hA]
    exact actualUnitCurvatureIntertwining F hAtlas γ hγ C D hC hD u
  have hRD : RD=A*RC*B := by
    rw [←hR,Matrix.mul_assoc,hAB,Matrix.mul_one]
  change (∑ i,RC i i)=∑ i,RD i i
  rw [hRD,Matrix.mul_assoc,actualMatrixTraceCyclic,Matrix.mul_assoc,hBA,Matrix.mul_one]

end
end HomogeneousRanders
