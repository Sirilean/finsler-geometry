import HomogeneousRanders.ActualNonscalarJacobiRates

/-! Genuine fourth derivative of the canonical Jacobi norm at its
zero initial value. All derivatives are ordinary derivatives of
the actual coordinate metric, curvature, and vector fields.
No parallel-frame assumption or formal Taylor coefficients are
used. The identity is M''''(0)=-8 g(R J'(0),J'(0)). -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set

theorem bilinearZeroFirstDerivative {n : ℕ}
    (G : ℝ→Matrix (Fin n) (Fin n) ℝ) (u w : ℝ→Vec (Fin n))
    (hG : ∀ i j,ContDiffAt ℝ ∞ (fun t=>G t i j) 0)
    (hu : ContDiffAt ℝ ∞ u 0) (hw : ContDiffAt ℝ ∞ w 0) (hu0 : u 0=0) :
    HasDerivAt (fun t=>bilinear (G t) (u t) (w t))
      (bilinear (G 0) (deriv u 0) (w 0)) 0 := by
  let Gd := fun i j=>deriv (fun t=>G t i j) 0
  have h := bilinearCurveDerivative G u w 0 Gd _ _
    (fun i j=>((hG i j).differentiableAt (by simp)).hasDerivAt)
    ((hu.differentiableAt (by simp)).hasDerivAt)
    ((hw.differentiableAt (by simp)).hasDerivAt)
  simpa [hu0,bilinear] using h

theorem bilinearSecondDerivativeBothZero {n : ℕ}
    (G : ℝ→Matrix (Fin n) (Fin n) ℝ) (u w : ℝ→Vec (Fin n))
    (hG : ∀ i j,ContDiffAt ℝ ∞ (fun t=>G t i j) 0)
    (hu : ContDiffAt ℝ ∞ u 0) (hw : ContDiffAt ℝ ∞ w 0)
    (hu0 : u 0=0) (hw0 : w 0=0) :
    deriv (deriv (fun t=>bilinear (G t) (u t) (w t))) 0=
      2*bilinear (G 0) (deriv u 0) (deriv w 0) := by
  let Gd := fun t i j=>deriv (fun r=>G r i j) t
  let M := fun t=>bilinear (G t) (u t) (w t)
  let A := fun t=>bilinear (Gd t) (u t) (w t)
  let B := fun t=>bilinear (G t) (deriv u t) (w t)
  let C := fun t=>bilinear (G t) (u t) (deriv w t)
  have hnearG : ∀ᶠ t in nhds 0,∀ i j,DifferentiableAt ℝ (fun r=>G r i j) t := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    exact (((hG i j).of_le (m := 1) (by simp)).eventually (by simp)).mono (fun _ h=>h.differentiableAt le_rfl)


  have hU := (hu.of_le (m := 1) (by simp)).eventually (by simp)
  have hW := (hw.of_le (m := 1) (by simp)).eventually (by simp)
  have hM : deriv M=ᶠ[nhds 0] (fun t=>A t+B t+C t) := by
    filter_upwards [hnearG,hU,hW] with t htG htU htW
    exact (bilinearCurveDerivative G u w t (Gd t) _ _
      (fun i j=>(htG i j).hasDerivAt)
      (htU.differentiableAt le_rfl).hasDerivAt
      (htW.differentiableAt le_rfl).hasDerivAt).deriv
  have hA : HasDerivAt A 0 0 := by
    have h := bilinearZeroFirstDerivative Gd u w (fun i j=>((hG i j).fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))) hu hw hu0
    simpa [A,hw0,bilinear] using h
  have hB : HasDerivAt B (bilinear (G 0) (deriv u 0) (deriv w 0)) 0 := by
    have h := bilinearCurveDerivative G (deriv u) w 0 (Gd 0) _ _
      (fun i j=>((hG i j).differentiableAt (by simp)).hasDerivAt)
      ((show ContDiffAt ℝ ∞ (deriv u) 0 from (hu.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))).differentiableAt (by simp)).hasDerivAt
      ((hw.differentiableAt (by simp)).hasDerivAt)
    simpa [B,hw0,bilinear] using h
  have hC : HasDerivAt C (bilinear (G 0) (deriv u 0) (deriv w 0)) 0 :=
    bilinearZeroFirstDerivative G u (deriv w) hG hu ((hw.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))) hu0
  rw [hM.deriv_eq]
  convert ((hA.add hB).add hC).deriv using 1; ring


theorem jacobiNormFourthFromRates (M B E P Q : ℝ→ℝ) (K : ℝ)
    (hRates : ∀ᶠ t in nhds 0,HasDerivAt M (2*B t) t ∧
      HasDerivAt B (E t-P t) t ∧ HasDerivAt E (-2*Q t) t)
    (hPs : ContDiffAt ℝ ∞ P 0)
    (hP : deriv (deriv P) 0=2*K) (hQ : HasDerivAt Q K 0) :
    deriv (deriv (deriv (deriv M))) 0= -8*K := by
  have hM : deriv M=ᶠ[nhds 0] (fun t=>2*B t) :=
    hRates.mono (fun t ht=>ht.1.deriv)
  have hM2 : deriv (deriv M)=ᶠ[nhds 0] (fun t=>2*(E t-P t)) := by
    filter_upwards [hM.eventuallyEq_nhds,hRates] with t ht hr
    rw [ht.deriv_eq]
    exact (hr.2.1.const_mul 2).deriv
  have hU := (hPs.of_le (m := 1) (by simp)).eventually (by simp)
  have hM3 : deriv (deriv (deriv M))=ᶠ[nhds 0] (fun t=>2*((-2)*Q t-deriv P t)) := by
    filter_upwards [hM2.eventuallyEq_nhds,hRates,hU] with t ht hr hu
    rw [ht.deriv_eq]
    exact ((hr.2.2.sub (hu.differentiableAt le_rfl).hasDerivAt).const_mul 2).deriv
  have hPd := ((show ContDiffAt ℝ ∞ (deriv P) 0 from (hPs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))).differentiableAt (by simp)).hasDerivAt
  rw [hP] at hPd
  rw [hM3.deriv_eq]
  convert (((hQ.const_mul (-2)).sub hPd).const_mul 2).deriv using 1; ring

theorem actualChartJacobiNormFourthAtZero {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (γ J : ℝ→Vec ι) (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J)
    (hJ0 : J 0=0) (ht : γ 0∈C.X '' C.U) :
    let q := fun r=>C.Y (γ r)
    let v := deriv q
    let j := fun r=>fderiv ℝ C.Y (γ r) (J r)
    let L := chartEnergy F C
    let G := fun r=>gMatrix L (q r) (v r)
    let R := fun r=>curvatureMatrix L (q r) (v r)
    let M := fun r=>bilinear (G r) (j r) (j r)
    deriv (deriv (deriv (deriv M))) 0=
      -8*bilinear (G 0) (matrixAct (R 0) (deriv j 0)) (deriv j 0) := by
  let q := fun r=>C.Y (γ r)
  let v := deriv q
  let j := fun r=>fderiv ℝ C.Y (γ r) (J r)
  let L := chartEnergy F C
  let G := fun r=>gMatrix L (q r) (v r)
  let R := fun r=>curvatureMatrix L (q r) (v r)
  let D := fun r=>coordinateCovariantAt L q v j r
  let U := fun r=>matrixAct (R r) (j r)
  let M := fun r=>bilinear (G r) (j r) (j r)
  let B := fun r=>bilinear (G r) (D r) (j r)
  let E := fun r=>bilinear (G r) (D r) (D r)
  let P := fun r=>bilinear (G r) (U r) (j r)
  let Q := fun r=>bilinear (G r) (U r) (D r)
  let K := bilinear (G 0) (matrixAct (R 0) (deriv j 0)) (deriv j 0)
  obtain ⟨hqt,hqs,_,hvt⟩ := geodesicChartVelocity F C γ hγ 0 ht
  have hvs : ContDiffAt ℝ ∞ v 0 := (hqs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  have hGs : ∀ i l,ContDiffAt ℝ ∞ (fun r=>G r i l) 0 :=
    fun i l=>by
      have h := (localGMatrixEntriesSmooth L (q 0) (v 0)
        (actualChartEnergyJointSmooth F C (q 0) (v 0) hqt hvt) i l).comp 0 (f := fun r => (q r, v r)) (hqs.prodMk hvs)
      exact h
  have hRs : ∀ i l,ContDiffAt ℝ ∞ (fun r=>R r i l) 0 :=
    fun i l=>by
      have h := (actualCurvatureEntriesSmooth F C (q 0) (v 0) hqt hvt i l).comp 0 (f := fun r => (q r, v r)) (hqs.prodMk hvs)
      exact h
  have hjs := actualChartJacobiSmooth F C γ J hγ hJ 0 ht
  have hDs := actualCoordinateCovariantSmooth F C γ J hγ hJ 0 ht
  have hUs : ContDiffAt ℝ ∞ U 0 := by
    apply contDiffAt_pi.mpr
    intro i
    unfold U matrixAct
    exact ContDiffAt.sum (s := Finset.univ) (fun l hl=>(hRs i l).mul ((contDiffAt_pi.mp hjs) l))
  have hPs : ContDiffAt ℝ ∞ P 0 := by
    unfold P bilinear
    exact ContDiffAt.sum (s := Finset.univ) (fun i hi=>ContDiffAt.sum (s := Finset.univ) (fun l hl=>
      ((hGs i l).mul ((contDiffAt_pi.mp hUs) i)).mul ((contDiffAt_pi.mp hjs) l)))
  have hj0 : j 0=0 := by simp [j,hJ0]
  have hU0 : U 0=0 := by unfold U;rw [hj0];funext i; simp [matrixAct]
  have hD0 : D 0=deriv j 0 := by unfold D coordinateCovariantAt;rw [hj0,map_zero,add_zero]
  let Rd := fun i l=>deriv (fun t=>R t i l) 0
  have hUd := matrixActCurveDerivative R j 0 Rd (deriv j 0)
    (fun i l=>((hRs i l).differentiableAt (by simp)).hasDerivAt)
    ((hjs.differentiableAt (by simp)).hasDerivAt)
  have hUd0 : deriv U 0=matrixAct (R 0) (deriv j 0) := by
    rw [hUd.deriv,hj0]
    funext i; simp [matrixAct]
  have hP : deriv (deriv P) 0=2*K := by
    rw [bilinearSecondDerivativeBothZero G U j hGs hUs hjs hU0 hj0,hUd0]
  have hQ := bilinearZeroFirstDerivative G U D hGs hUs hDs hU0
  rw [hUd0,hD0] at hQ
  obtain ⟨W,hWo,himage⟩ := C.relativelyOpen
  have hW : γ 0∈W := by rw [himage] at ht;exact ht.1
  have hnear : ∀ᶠ t in nhds 0,γ t∈C.X '' C.U := by
    filter_upwards [hγ.1.continuous.continuousAt.eventually (hWo.mem_nhds hW)] with t ht
    rw [himage]
    exact ⟨ht,(hγ.2.1 t).1⟩
  have hRates : ∀ᶠ t in nhds 0,HasDerivAt M (2*B t) t ∧
      HasDerivAt B (E t-P t) t ∧ HasDerivAt E (-2*Q t) t :=
    hnear.mono (fun t ht=>actualChartJacobiNormRatesNonscalar F C γ J hγ hJ t ht)
  exact jacobiNormFourthFromRates M B E P Q K hRates hPs hP hQ


theorem actualChartJacobiNormInitialDerivatives {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (γ J : ℝ→Vec ι) (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J)
    (hJ0 : J 0=0) (ht : γ 0∈C.X '' C.U) :
    let q := fun r=>C.Y (γ r)
    let v := deriv q
    let j := fun r=>fderiv ℝ C.Y (γ r) (J r)
    let L := chartEnergy F C
    let G := fun r=>gMatrix L (q r) (v r)
    let M := fun r=>bilinear (G r) (j r) (j r)
    M 0=0 ∧ deriv M 0=0 ∧
      deriv (deriv M) 0=2*bilinear (G 0) (deriv j 0) (deriv j 0) ∧
      deriv (deriv (deriv M)) 0=0 := by
  let q := fun r=>C.Y (γ r)
  let v := deriv q
  let j := fun r=>fderiv ℝ C.Y (γ r) (J r)
  let L := chartEnergy F C
  let G := fun r=>gMatrix L (q r) (v r)
  let R := fun r=>curvatureMatrix L (q r) (v r)
  let D := fun r=>coordinateCovariantAt L q v j r
  let U := fun r=>matrixAct (R r) (j r)
  let M := fun r=>bilinear (G r) (j r) (j r)
  let B := fun r=>bilinear (G r) (D r) (j r)
  let E := fun r=>bilinear (G r) (D r) (D r)
  let P := fun r=>bilinear (G r) (U r) (j r)
  let Q := fun r=>bilinear (G r) (U r) (D r)
  have hj0 : j 0=0 := by simp [j,hJ0]
  have hU0 : U 0=0 := by unfold U;rw [hj0];funext i; simp [matrixAct]
  have hD0 : D 0=deriv j 0 := by unfold D coordinateCovariantAt;rw [hj0,map_zero,add_zero]
  have hM0 : M 0=0 := by simp [M,hj0,bilinear]
  have hB0 : B 0=0 := by simp [B,hj0,bilinear]
  have hP0 : P 0=0 := by simp [P,hj0,bilinear]
  have hQ0 : Q 0=0 := by simp [Q,hU0,bilinear]
  obtain ⟨W,hWo,himage⟩ := C.relativelyOpen
  have hW : γ 0∈W := by rw [himage] at ht;exact ht.1
  have hnear : ∀ᶠ t in nhds 0,γ t∈C.X '' C.U := by
    filter_upwards [hγ.1.continuous.continuousAt.eventually (hWo.mem_nhds hW)] with t ht
    rw [himage];exact ⟨ht,(hγ.2.1 t).1⟩
  have hRates : ∀ᶠ t in nhds 0,HasDerivAt M (2*B t) t ∧
      HasDerivAt B (E t-P t) t ∧ HasDerivAt E (-2*Q t) t :=
    hnear.mono (fun t ht=>actualChartJacobiNormRatesNonscalar F C γ J hγ hJ t ht)
  have hR0 := hRates.self_of_nhds
  have hM1 : deriv M=ᶠ[nhds 0] (fun t=>2*B t) := hRates.mono (fun t ht=>ht.1.deriv)
  have hM2 : deriv (deriv M)=ᶠ[nhds 0] (fun t=>2*(E t-P t)) := by
    filter_upwards [hM1.eventuallyEq_nhds,hRates] with t ht hr
    rw [ht.deriv_eq];exact (hr.2.1.const_mul 2).deriv
  obtain ⟨hq,hqs,_,hv⟩ := geodesicChartVelocity F C γ hγ 0 ht
  have hvs : ContDiffAt ℝ ∞ v 0 := (hqs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  have hGs : ∀ i l,ContDiffAt ℝ ∞ (fun r=>G r i l) 0 :=
    fun i l=>by
      have h := (localGMatrixEntriesSmooth L (q 0) (v 0)
        (actualChartEnergyJointSmooth F C (q 0) (v 0) hq hv) i l).comp 0 (f := fun r => (q r, v r)) (hqs.prodMk hvs)
      exact h
  have hRs : ∀ i l,ContDiffAt ℝ ∞ (fun r=>R r i l) 0 :=
    fun i l=>by
      have h := (actualCurvatureEntriesSmooth F C (q 0) (v 0) hq hv i l).comp 0 (f := fun r => (q r, v r)) (hqs.prodMk hvs)
      exact h
  have hjs := actualChartJacobiSmooth F C γ J hγ hJ 0 ht
  have hUs : ContDiffAt ℝ ∞ U 0 := by
    apply contDiffAt_pi.mpr
    intro i
    unfold U matrixAct
    exact ContDiffAt.sum (s := Finset.univ) (fun l hl=>(hRs i l).mul ((contDiffAt_pi.mp hjs) l))
  have hPd := bilinearZeroFirstDerivative G U j hGs hUs hjs hU0
  rw [hj0] at hPd
  have hPzero : HasDerivAt P 0 0 := by simpa [P,bilinear] using hPd
  have hEzero : HasDerivAt E 0 0 := by simpa [hQ0] using hR0.2.2
  refine ⟨hM0,by rw [hR0.1.deriv,hB0,mul_zero],?_,?_⟩
  · rw [hM1.deriv_eq,(hR0.2.1.const_mul 2).deriv,hP0,sub_zero]
    unfold E;rw [hD0]
  · rw [hM2.deriv_eq]
    simpa using ((hEzero.sub hPzero).const_mul 2).deriv

end
end HomogeneousRanders
