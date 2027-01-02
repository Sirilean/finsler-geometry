import HomogeneousRanders.ActualFrameTraceAlgebra

/-! A real normal Jacobi field in an actual parallel frame has
the ordinary matrix Jacobi equation. The coefficient derivatives
are computed through the true chart Gram and canonical covariant
rates, not stipulated by choosing a frame. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped ContDiff BigOperators

theorem actualNormalParallelCoordinates {n : ℕ} (hn : 1≤n)
    (F : SphereMetric (Fin (n+1))) (γ : ℝ→Vec (Fin (n+1))) (hγ : UnitGeodesic n F γ)
    (C : SphereChart (Fin (n+1)) n) (t : ℝ) (hC : γ t∈C.X '' C.U)
    (E : Fin (n-1)→Vec (Fin (n+1))) (J : Vec (Fin (n+1)))
    (hE : ∀ i,Tangent (γ t) (E i)) (hJ : Tangent (γ t) J)
    (hN : ∀ i,fibreHessian F.F (γ t) (deriv γ t) (deriv γ t) (E i)=0)
    (hJN : fibreHessian F.F (γ t) (deriv γ t) (deriv γ t) J=0)
    (hGram : ∀ i j,fibreHessian F.F (γ t) (deriv γ t) (E i) (E j)=if i=j then 1 else 0) :
    J=∑ i,fibreHessian F.F (γ t) (deriv γ t) (J) (E i) • E i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  let q := C.Y (γ t)
  let v := deriv (fun r=>C.Y (γ r)) t
  let G := gMatrix (chartEnergy F C) q v
  let e := fun i=>fderiv ℝ C.Y (γ t) (E i)
  let z := fderiv ℝ C.Y (γ t) J
  obtain ⟨hq,_,hv,hvn⟩ := geodesicChartVelocity F C γ hγ t hC
  change fderiv ℝ C.X q v=deriv γ t at hv
  have hX : C.X q=γ t := C.rightInverse _ hC
  have he : ∀ i,fderiv ℝ C.X q (e i)=E i := by
    intro i;unfold e;rw [←hX]
    exact chartDifferentialInverseOnTangent C q _ hq (hX ▸ hE i)
  have hj : fderiv ℝ C.X q z=J := by
    unfold z;rw [←hX]
    exact chartDifferentialInverseOnTangent C q _ hq (hX ▸ hJ)
  have hSym : G.transpose=G := actualChartMetricSymmetric F C q v hq hvn
  have hG : ∀ i j,bilinear G (e i) (e j)=if i=j then 1 else 0 := by
    intro i j
    have h := actualChartPairAmbientRegistration F C γ hγ t hC (e i) (e j)
    change bilinear G (e i) (e j)=fibreHessian F.F (γ t) (deriv γ t) (fderiv ℝ C.X q (e i)) (fderiv ℝ C.X q (e j)) at h
    rw [he,he] at h
    exact h.trans (hGram i j)
  have hzN : bilinear G v z=0 := by
    have h := actualChartPairAmbientRegistration F C γ hγ t hC v z
    change bilinear G (v) (z)=fibreHessian F.F (γ t) (deriv γ t) (fderiv ℝ C.X q (v)) (fderiv ℝ C.X q (z)) at h
    rw [hv,hj] at h
    exact h.trans hJN
  have hvv : bilinear G v v=1 := by
    have h := actualChartPairAmbientRegistration F C γ hγ t hC v v
    change bilinear G (v) (v)=fibreHessian F.F (γ t) (deriv γ t) (fderiv ℝ C.X q (v)) (fderiv ℝ C.X q (v)) at h
    rw [hv] at h
    have hz := hγ.2.1 t
    have hyn : deriv γ t≠0 := by intro he;have hu:=hz.2.2;rw [he,F.zero _ hz.1] at hu;norm_num at hu
    rw [energyHessianEulerActual F _ _ _ hz.1 hz.2.1 hz.2.1 hyn,
      energyEulerActual F _ _ hz.1 hz.2.1 hyn] at h
    unfold energy at h
    rw [hz.2.2] at h
    linarith
  have hvE : ∀ i,bilinear G v (e i)=0 := by
    intro i
    have h := actualChartPairAmbientRegistration F C γ hγ t hC v (e i)
    change bilinear G (v) (e i)=fibreHessian F.F (γ t) (deriv γ t) (fderiv ℝ C.X q (v)) (fderiv ℝ C.X q (e i)) at h
    rw [hv,he] at h
    exact h.trans (hN i)
  let f : Fin (k+1) → Vec (Fin (k+1)) := Fin.snoc e v


  have hf : ∀ i j,bilinear G (f i) (f j)=if i=j then 1 else 0 := by
    intro i j


    refine Fin.lastCases ?_ (fun i=>?_) i <;> refine Fin.lastCases ?_ (fun j=>?_) j
    · simpa [f] using hvv
    · simpa [f,Ne.symm (Fin.castSucc_ne_last j)] using hvE j
    · rw [bilinearSymmetric G hSym]; simpa [f] using hvE i
    · simpa [f] using hG i j

  have hRec := actualFrameSynthesisReconstruction G f hf z
  have hsum : (∑ i,bilinear G (f i) z • f i)=
      (∑ i : Fin k,bilinear G (e i) z • e i)+bilinear G v z • v := by
    rw [Fin.sum_univ_castSucc]; simp [f]


  rw [hsum,hzN,zero_smul,add_zero] at hRec
  have hh := congrArg (fderiv ℝ C.X q) hRec
  rw [map_sum,hj] at hh
  simp_rw [map_smul,he] at hh
  have heq : ∀ i,bilinear G (e i) z=fibreHessian F.F (γ t) (deriv γ t) J (E i) := by
    intro i
    have h := actualChartPairAmbientRegistration F C γ hγ t hC z (e i)
    change bilinear G (z) (e i)=fibreHessian F.F (γ t) (deriv γ t) (fderiv ℝ C.X q (z)) (fderiv ℝ C.X q (e i)) at h
    rw [hj,he] at h
    exact (bilinearSymmetric G hSym _ _).trans h
  simp_rw [heq] at hh
  exact hh.symm

theorem actualParallelJacobiPairDerivatives {n : ℕ}
    (F : SphereMetric (Fin (n+1))) (γ J : ℝ→Vec (Fin (n+1)))
    (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J)
    (hAtlas : HasAtlas (ι:=Fin (n+1)) n)
    (T : ℝ) (W : ℝ→Vec (Fin (n+1)))
    (hWd : ∀ t∈Icc 0 T,HasDerivAt W (actualParallelCoefficientAlong F γ hγ hAtlas t (W t)) t)
    (hWt : ∀ t∈Icc 0 T,Tangent (γ t) (W t))
    (t : ℝ) (ht : t∈Ioo 0 T)
    (C : SphereChart (Fin (n+1)) n) (hC : γ t∈C.X '' C.U) :
    let D := actualAmbientCovariant F γ J hγ hAtlas
    let Q := fun r=>fibreHessian F.F (γ r) (deriv γ r) (J r) (W r)
    let P := fun r=>fibreHessian F.F (γ r) (deriv γ r) (D r) (W r)
    let q := fun r=>C.Y (γ r)
    let v := deriv q
    let j := fun r=>fderiv ℝ C.Y (γ r) (J r)
    let w := fun r=>fderiv ℝ C.Y (γ r) (W r)
    HasDerivAt Q (P t) t ∧
      HasDerivAt P (-bilinear (gMatrix (chartEnergy F C) (q t) (v t))
        (matrixAct (curvatureMatrix (chartEnergy F C) (q t) (v t)) (j t)) (w t)) t := by
  let D := actualAmbientCovariant F γ J hγ hAtlas
  let Q := fun r=>fibreHessian F.F (γ r) (deriv γ r) (J r) (W r)
  let P := fun r=>fibreHessian F.F (γ r) (deriv γ r) (D r) (W r)
  let q := fun r=>C.Y (γ r)
  let v := deriv q
  let j := fun r=>fderiv ℝ C.Y (γ r) (J r)
  let w := fun r=>fderiv ℝ C.Y (γ r) (W r)
  let L := chartEnergy F C
  let G := fun r=>gMatrix L (q r) (v r)
  let N := sprayVerticalMatrix L (q t) (v t)
  let R := curvatureMatrix L (q t) (v t)
  let jd := fun r=>coordinateCovariantAt L q v j r
  obtain ⟨hqt,hqs,_,hvt⟩ := geodesicChartVelocity F C γ hγ t hC
  have hq := (hqs.differentiableAt (by simp)).hasDerivAt
  have hv : HasDerivAt v ((-2:ℝ) • spray L (q t) (v t)) t := by
    have hd : ContDiffAt ℝ ∞ v t := (hqs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
    have he : deriv v t = (-2:ℝ) • spray L (q t) (v t) := hγ.2.2 C t hC
    rw [←he]
    exact (hd.differentiableAt (by simp)).hasDerivAt
  have hG : ∀ i l,HasDerivAt (fun r=>G r i l) ((N.transpose*G t+G t*N) i l) t :=
    fun i l=>by
      have h := chartMetricEntryAlongGeodesic L q v t i l hq hv
        (actualChartEnergyJointSmooth F C (q t) (v t) hqt hvt)
      rw [←actualCanonicalMetricAlongGeodesic F C q v t hqt hvt hq hv] at h
      exact h
  have hj := ((actualChartJacobiSmooth F C γ J hγ hJ t hC).differentiableAt (by simp)).hasDerivAt
  have hjd := ((actualCoordinateCovariantSmooth F C γ J hγ hJ t hC).differentiableAt (by simp)).hasDerivAt
  have hw := actualAmbientParallelChartEquation F γ hγ hAtlas T W hWd hWt C t ht hC
  have h1 := covariantMetricDerivative G N j w t _ _ hG hj hw
  have h2 := covariantMetricDerivative G N jd w t _ _ hG hjd hw
  have hJ' : deriv j t+matrixAct N (j t)=jd t := by
    unfold jd
    exact (actualCoordinateCovariantEq F C q v j t hqt hvt).symm
  have hJ'' : deriv jd t+matrixAct N (jd t)= -matrixAct R (j t) := by
    refine (actualCoordinateCovariantEq F C q v jd t hqt hvt).symm.trans ?_
    exact actualCoordinateJacobiSecondCovariant F C γ J hγ hJ t hC
  rw [hJ',neg_add_cancel,show bilinear (G t) (j t) 0=0 by simp [bilinear],add_zero] at h1
  rw [hJ'',neg_add_cancel,show bilinear (G t) (jd t) 0=0 by simp [bilinear],add_zero,
    show bilinear (G t) (-matrixAct R (j t)) (w t)= -bilinear (G t) (matrixAct R (j t)) (w t) by
      rw [←neg_one_smul ℝ, bilinearSmulFirst];ring] at h2
  obtain ⟨U,hU,hCU⟩ := C.relativelyOpen
  have hUt : γ t∈U := by rw [hCU] at hC;exact hC.1
  have hnear : ∀ᶠ r in nhds t,r∈Ioo 0 T ∧ γ r∈C.X '' C.U := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2,hγ.1.continuous.continuousAt.eventually (hU.mem_nhds hUt)] with r hr hrU
    exact ⟨hr,by rw [hCU];exact ⟨hrU,(hγ.2.1 r).1⟩⟩
  have hwLift : ∀ r∈Ioo 0 T,∀ hr : γ r∈C.X '' C.U,fderiv ℝ C.X (q r) (w r)=W r := by
    intro r hr hCr
    have hx := C.rightInverse _ hCr
    unfold w
    rw [←hx]
    exact chartDifferentialInverseOnTangent C _ _ (chartInverseInDomain C _ hCr)
      (hx ▸ hWt r ⟨hr.1.le,hr.2.le⟩)
  have heQ : (fun r=>bilinear (G r) (j r) (w r))=ᶠ[nhds t] Q := by
    filter_upwards [hnear] with r hr
    have h := actualChartPairAmbientRegistration F C γ hγ r hr.2 (j r) (w r)
    change bilinear (G r) (j r) (w r)=fibreHessian F.F (γ r) (deriv γ r) (fderiv ℝ C.X (q r) (j r)) (fderiv ℝ C.X (q r) (w r)) at h
    have hl : fderiv ℝ C.X (q r) (j r)=J r := chartJacobiLiftActual F C γ J hJ r hr.2
    rwa [hl,hwLift r hr.1 hr.2] at h
  have heP : (fun r=>bilinear (G r) (jd r) (w r))=ᶠ[nhds t] P := by
    filter_upwards [hnear] with r hr
    have h := actualChartPairAmbientRegistration F C γ hγ r hr.2 (jd r) (w r)
    change bilinear (G r) (jd r) (w r)=fibreHessian F.F (γ r) (deriv γ r) (fderiv ℝ C.X (q r) (jd r)) (fderiv ℝ C.X (q r) (w r)) at h
    rw [hwLift r hr.1 hr.2] at h
    unfold P D
    rw [actualAmbientCovariantRegistration F C γ J hγ hJ hAtlas r hr.2]
    exact h
  have h1' : HasDerivAt Q (P t) t := by rw [←heP.eq_of_nhds];exact h1.congr_of_eventuallyEq heQ.symm
  exact ⟨h1',
    h2.congr_of_eventuallyEq heP.symm⟩

end
end HomogeneousRanders
