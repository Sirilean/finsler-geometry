import HomogeneousRanders.ActualMixedPhaseZeros

/-! Fixed flag normal eigenvalue with its actual energy factor;
specialized to a unit speed canonical geodesic, this factor is one. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem actualFixedFlagNormalOperatorAlongGeodesic {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (q v : ℝ → Vec (Fin n)) (t : ℝ)
    (hqt : q t∈C.U) (hvt : v t≠0)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v ((-2:ℝ) • spray (chartEnergy F C) (q t) (v t)) t)
    (κ : ℝ) (hK : FlagEquation (chartEnergy F C) (q t) (v t) κ) :
    ∀ u,
      bilinear (gMatrix (chartEnergy F C) (q t) (v t)) (v t) u=0 →
      matrixAct (curvatureMatrix (chartEnergy F C) (q t) (v t)) u= (κ*(2*chartEnergy F C (q t) (v t))) • u := by
  let L := chartEnergy F C
  let G := gMatrix L (q t) (v t)
  let R := curvatureMatrix L (q t) (v t)
  let y := v t
  have hG : G.transpose=G := actualChartMetricSymmetric F C (q t) (v t) hqt hvt
  have hGR : (G*R).transpose=G*R :=
    actualCanonicalCurvatureSelfAdjointAlongGeodesic F C q v t hqt hvt hq hv
  have hRy : matrixAct R y=0 := actualCanonicalRadialCurvatureAlongGeodesic F C q v t hqt hvt hq hv
  have hself : ∀ u w, bilinear G (matrixAct R u) w=bilinear G u (matrixAct R w) := by
    intro u w
    rw [bilinearSymmetric G hG (matrixAct R u) w,bilinearMatrixPairing,bilinearMatrixPairing,
      ←matrixActMulActual,←matrixActMulActual]
    rw [←bilinearMatrixPairing,←bilinearMatrixPairing]
    exact bilinearSymmetric (G*R) hGR _ _
  have hnormal : ∀ u, bilinear G y u=0 → bilinear G y (matrixAct R u)=0 := by
    intro u hu
    rw [←hself y u,hRy]
    simp [bilinear]
  have hpos : ∀ u, u≠0 → 0<bilinear G u u :=
    fun u hu => actualChartMatrixPositive F C (q t) (v t) u hqt hvt hu
  exact scalarNormalOperator G R y _ hG hpos hself hnormal hK


theorem actualUnitFlagNormalOperator {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (γ : ℝ → Vec ι) (hγ : UnitGeodesic n F γ) (κ : ℝ)
    (hflag : ConstantFlag n F κ) (t : ℝ) (ht : γ t∈C.X '' C.U) :
    let q := fun r => C.Y (γ r)
    let L := chartEnergy F C
    ∀ u, bilinear (gMatrix L (q t) (deriv q t)) (deriv q t) u=0 →
      matrixAct (curvatureMatrix L (q t) (deriv q t)) u=κ • u := by
  let q := fun r => C.Y (γ r)
  let v := deriv q
  let L := chartEnergy F C
  obtain ⟨hqt,hqs,hvel,hvt⟩ := geodesicChartVelocity F C γ hγ t ht
  have hq : HasDerivAt q (v t) t := (hqs.differentiableAt (by simp)).hasDerivAt
  have hv : HasDerivAt v ((-2:ℝ) • spray L (q t) (v t)) t := by
    have hd : ContDiffAt ℝ (⊤ : ℕ∞) v t := (hqs.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
    have he : deriv v t = (-2:ℝ) • spray L (q t) (v t) := hγ.2.2 C t ht
    rw [←he]
    exact (hd.differentiableAt (by simp)).hasDerivAt
  have h := actualFixedFlagNormalOperatorAlongGeodesic F C q v t hqt hvt hq hv κ
    (hflag.2 C (q t) (v t) hqt hvt)
  have hE : 2*L (q t) (v t)=1 := by
    unfold L chartEnergy energy
    rw [C.rightInverse _ ht,hvel,(hγ.2.1 t).2.2]
    norm_num
  simpa [L,hE] using h

end
end HomogeneousRanders
