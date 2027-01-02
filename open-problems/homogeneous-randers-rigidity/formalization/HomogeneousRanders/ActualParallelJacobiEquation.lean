import HomogeneousRanders.ActualParallelCurvatureMatrix

/-! Connect the actual normal angular Jacobi tensor to the
actual curvature matrix in the constructed parallel frame.
Both entries of Y' and of V'=-RY are actual differentiated
Finsler metric pairings along the original geodesic. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped BigOperators ContDiff

theorem actualNormalJacobiMatrixRate {n : ℕ} (hn : 1≤n)
    (F : SphereMetric (Fin (n+1))) (γ : ℝ→Vec (Fin (n+1))) (hγ : UnitGeodesic n F γ)
    (hAtlas : HasAtlas (ι:=Fin (n+1)) n) (T : ℝ)
    (E J : Fin (n-1)→ℝ→Vec (Fin (n+1))) (hJ : ∀ j,NormalJacobi n F γ (J j))
    (hEd : ∀ i t,t∈Icc 0 T→HasDerivAt (E i)
      (actualParallelCoefficientAlong F γ hγ hAtlas t (E i t)) t)
    (hEt : ∀ i t,t∈Icc 0 T→Tangent (γ t) (E i t))
    (hEN : ∀ i t,t∈Icc 0 T→fibreHessian F.F (γ t) (deriv γ t) (deriv γ t) (E i t)=0)
    (hGram : ∀ i j t,t∈Icc 0 T→fibreHessian F.F (γ t) (deriv γ t) (E i t) (E j t)=if i=j then 1 else 0)
    (t : ℝ) (ht : t∈Ioo 0 T) :
    let Y : ℝ→Matrix (Fin (n-1)) (Fin (n-1)) ℝ:=fun r i j=>fibreHessian F.F (γ r) (deriv γ r) (J j r) (E i r)
    let V : ℝ→Matrix (Fin (n-1)) (Fin (n-1)) ℝ:=fun r i j=>fibreHessian F.F (γ r) (deriv γ r)
      (actualAmbientCovariant F γ (J j) hγ hAtlas r) (E i r)
    let R := actualFrameCurvature F γ hγ hAtlas E
    ∀ i j,HasDerivAt (fun r=>Y r i j) (V t i j) t ∧
      HasDerivAt (fun r=>V r i j) ((-R t*Y t) i j) t := by
  let Y : ℝ→Matrix (Fin (n-1)) (Fin (n-1)) ℝ:=fun r i j=>fibreHessian F.F (γ r) (deriv γ r) (J j r) (E i r)
  let V : ℝ→Matrix (Fin (n-1)) (Fin (n-1)) ℝ:=fun r i j=>fibreHessian F.F (γ r) (deriv γ r)
      (actualAmbientCovariant F γ (J j) hγ hAtlas r) (E i r)
  let R := actualFrameCurvature F γ hγ hAtlas E
  let C := actualCurveChosenChart hAtlas γ (fun r=>(hγ.2.1 r).1) t
  have hC := actualCurveChosenChartMember hAtlas γ (fun r=>(hγ.2.1 r).1) t
  let q := C.Y (γ t)
  let v := deriv (fun r=>C.Y (γ r)) t
  let G := gMatrix (chartEnergy F C) q v
  let RC := curvatureMatrix (chartEnergy F C) q v
  let e := fun i=>fderiv ℝ C.Y (γ t) (E i t)
  let j := fun i=>fderiv ℝ C.Y (γ t) (J i t)
  have htI : t∈Icc 0 T := ⟨ht.1.le,ht.2.le⟩
  intro _ _ _ a b
  have h := actualParallelJacobiPairDerivatives F γ (J b) hγ (hJ b) hAtlas T (E a) (hEd a) (hEt a) t ht C hC
  refine ⟨h.1,?_⟩
  have hExp := actualNormalParallelCoordinates hn F γ hγ C t hC
    (fun i=>E i t) (J b t) (fun i=>hEt i t htI) ((hJ b).2.1 t).1
    (fun i=>hEN i t htI) ((hJ b).2.1 t).2 (fun i j=>hGram i j t htI)
  have hj : j b=∑ i,Y t i b • e i := by
    unfold j
    rw [hExp,map_sum]
    simp only [map_smul]
    rfl
  have hR : ∀ a b,R t a b=bilinear G (matrixAct RC (e b)) (e a) := by
    intro a b
    rw [show R t=actualFrameCurvatureChartRead F γ C E t from
      actualFrameCurvatureRegistration F γ hγ hAtlas E t (fun i=>hEt i t htI) C hC]
    rfl
  have hCoeff : -bilinear G (matrixAct RC (j b)) (e a)=(-R t*Y t) a b := by
    rw [hj]
    have hsum : matrixAct RC (∑ i,Y t i b • e i)=∑ i,Y t i b • matrixAct RC (e i) := by
      funext l
      unfold matrixAct
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hsum]
    have hpair : bilinear G (∑ i,Y t i b • matrixAct RC (e i)) (e a)=
        ∑ i,Y t i b*bilinear G (matrixAct RC (e i)) (e a) := by
      suffices ∀ S : Finset (Fin (n-1)), bilinear G (∑ i∈S,Y t i b • matrixAct RC (e i)) (e a) = ∑ i∈S,Y t i b * bilinear G (matrixAct RC (e i)) (e a) from this Finset.univ
      intro S
      induction S using Finset.induction_on with
      | empty => simp [bilinear]
      | @insert i S hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,bilinearAddFirst,bilinearSmulFirst,ih]
    rw [hpair,←Finset.sum_neg_distrib]
    simp only [Matrix.mul_apply,Matrix.neg_apply,hR]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  change HasDerivAt (fun r => V r a b) ((-R t*Y t) a b) t
  rw [←hCoeff]
  exact h.2

theorem actualFrameCurvatureTraceState {n : ℕ} (hn : 1≤n)
    (F : SphereMetric (Fin (n+1))) (γ : ℝ→Vec (Fin (n+1))) (hγ : UnitGeodesic n F γ)
    (hAtlas : HasAtlas (ι:=Fin (n+1)) n) (E : Fin (n-1)→ℝ→Vec (Fin (n+1)))
    (t : ℝ) (hEt : ∀ i,Tangent (γ t) (E i t))
    (hEN : ∀ i,fibreHessian F.F (γ t) (deriv γ t) (deriv γ t) (E i t)=0)
    (hGram : ∀ i j,fibreHessian F.F (γ t) (deriv γ t) (E i t) (E j t)=if i=j then 1 else 0) :
    (∑ i,actualFrameCurvature F γ hγ hAtlas E t i i)=
      stateRicci F (⟨(γ t,deriv γ t),hγ.2.1 t⟩ : UnitTangent F) := by
  let C := actualCurveChosenChart hAtlas γ (fun r=>(hγ.2.1 r).1) t
  have hC := actualCurveChosenChartMember hAtlas γ (fun r=>(hγ.2.1 r).1) t
  let q := fun r=>C.Y (γ r)
  let v := deriv q
  let G := gMatrix (chartEnergy F C) (q t) (v t)
  let R := curvatureMatrix (chartEnergy F C) (q t) (v t)
  let e := fun i=>fderiv ℝ C.Y (γ t) (E i t)
  obtain ⟨hqt,hqs,hvel,hvt⟩ := geodesicChartVelocity F C γ hγ t hC
  have hX : C.X (q t)=γ t := C.rightInverse _ hC
  have he : ∀ i,fderiv ℝ C.X (q t) (e i)=E i t := by
    intro i;unfold e;rw [←hX]
    exact chartDifferentialInverseOnTangent C _ _ hqt (hX ▸ hEt i)
  have hG : ∀ i j,bilinear G (e i) (e j)=if i=j then 1 else 0 := by
    intro i j
    have h := actualChartPairAmbientRegistration F C γ hγ t hC (e i) (e j)
    dsimp only at h
    rw [he,he] at h
    exact h.trans (hGram i j)
  have hN : ∀ i,bilinear G (v t) (e i)=0 := by
    intro i
    have h := actualChartPairAmbientRegistration F C γ hγ t hC (v t) (e i)
    dsimp only at h
    rw [hvel,he] at h
    exact h.trans (hEN i)
  have hV : bilinear G (v t) (v t)=1 := by
    have h := actualChartPairAmbientRegistration F C γ hγ t hC (v t) (v t)
    dsimp only at h
    rw [hvel] at h
    have hz := hγ.2.1 t
    have hyn : deriv γ t≠0 := by intro hh;have hu:=hz.2.2;rw [hh,F.zero _ hz.1] at hu;norm_num at hu
    rw [energyHessianEulerActual F _ _ _ hz.1 hz.2.1 hz.2.1 hyn,energyEulerActual F _ _ hz.1 hz.2.1 hyn] at h
    unfold energy at h
    rw [hz.2.2] at h
    linarith
  have hq := (hqs.differentiableAt (by simp)).hasDerivAt
  have hv : HasDerivAt v ((-2:ℝ) • spray (chartEnergy F C) (q t) (v t)) t := by
    have hvs : ContDiffAt ℝ ∞ v t := (hqs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
    have eq : deriv v t = (-2:ℝ) • spray (chartEnergy F C) (q t) (v t) := hγ.2.2 C t hC
    rw [←eq]; exact (hvs.differentiableAt (by simp)).hasDerivAt
  have hR := actualCanonicalRadialCurvatureAlongGeodesic F C q v t hqt hvt hq hv
  have h := actualNormalCurvatureTraceInFrame hn G R (v t) e
    (actualChartMetricSymmetric F C (q t) (v t) hqt hvt) hV hN hG hR
  have hState := actualStateRicciRegistration F hAtlas (⟨(γ t,deriv γ t),hγ.2.1 t⟩ : UnitTangent F)
    C (q t) (v t) hqt hX hvel
  rw [hState]
  exact h

end
end HomogeneousRanders
