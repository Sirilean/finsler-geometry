import HomogeneousRanders.ActualCovariantJacobiDerivative

/-! A smooth scalar eigenvalue along the real canonical geodesic
is constructed by projecting one fixed normal vector, using the
actual Hessian metric. It is not chosen independently at each time. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

theorem normalProjectionActual {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (v u : Vec (Fin n)) (hv : bilinear G v v≠0) :
    bilinear G v (u-(bilinear G v u/bilinear G v v) • v)=0 := by
  rw [sub_eq_add_neg,bilinearAddSecond,←neg_smul,bilinearSmulSecondActual]
  field_simp
  ring

theorem actualLocalScalarCurvature {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (hn : 2≤n)
    (γ : ℝ → Vec ι) (hγ : UnitGeodesic n F γ)
    (hflag : ScalarFlag n F) (ht : γ 0∈C.X '' C.U) :
    let q := fun r => C.Y (γ r)
    let v := deriv q
    let L := chartEnergy F C
    ∃ κ : ℝ → ℝ, ContDiffAt ℝ 1 κ 0 ∧
      ∀ᶠ t in nhds 0, ∀ u,
        bilinear (gMatrix L (q t) (v t)) (v t) u=0 →
        matrixAct (curvatureMatrix L (q t) (v t)) u=κ t • u := by
  let q := fun r => C.Y (γ r)
  let v := deriv q
  let L := chartEnergy F C
  let G := fun r => gMatrix L (q r) (v r)
  let R := fun r => curvatureMatrix L (q r) (v r)
  obtain ⟨hq0,hqs,_,hv0⟩ := geodesicChartVelocity F C γ hγ 0 ht
  have hp0 : ∀ u, u≠0 → 0<bilinear (G 0) u u :=
    fun u hu => actualChartMatrixPositive F C (q 0) (v 0) u hq0 hv0 hu
  obtain ⟨u0,hu0,hn0⟩ := positiveNormalExists hn (G 0) (v 0) hv0 hp0
  let U := fun r => u0-(bilinear (G r) (v r) u0/bilinear (G r) (v r) (v r)) • v r
  have hU0 : U 0=u0 := by simp [U,hn0]
  have hvS : ContDiffAt ℝ ∞ v 0 := (hqs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  have hGS : ∀ i j, ContDiffAt ℝ ∞ (fun r => G r i j) 0 := by
    intro i j
    have hs := localGMatrixEntriesSmooth L (q 0) (v 0)
      (actualChartEnergyJointSmooth F C (q 0) (v 0) hq0 hv0) i j
    exact hs.comp 0 (hqs.prodMk hvS)
  have hnum : ContDiffAt ℝ ∞ (fun r => bilinear (G r) (v r) u0) 0 := by
    unfold bilinear
    fun_prop
  have hden : ContDiffAt ℝ ∞ (fun r => bilinear (G r) (v r) (v r)) 0 := by
    unfold bilinear
    fun_prop
  have hUS : ContDiffAt ℝ ∞ U 0 := by
    exact contDiffAt_const.sub ((hnum.div hden (ne_of_gt (hp0 (v 0) hv0))).smul hvS)
  let κ := fun r => normalCurvatureCoefficient L (q r) (v r) (U r)
  have hkS : ContDiffAt ℝ ∞ κ 0 := by
    have h := localNormalCurvatureSmooth F C (q 0) (v 0) (U 0) hq0 hv0
        (by rw [hU0]; exact hu0)
    exact h.comp 0 ((hqs.prodMk hvS).prodMk hUS)
  refine ⟨κ,hkS.of_le (by simp),?_⟩
  obtain ⟨W,hW,himage⟩ := C.relativelyOpen
  have h0W : γ 0∈W := by rw [himage] at ht; exact ht.1
  have hnear : ∀ᶠ t in nhds 0, γ t∈C.X '' C.U := by
    filter_upwards [hγ.1.continuous.continuousAt.eventually (hW.mem_nhds h0W)] with t htw
    rw [himage]
    exact ⟨htw,(hγ.2.1 t).1⟩
  have hUne : ∀ᶠ t in nhds 0, U t≠0 := hUS.continuousAt.eventually_ne
    (by rw [hU0]; exact hu0)
  filter_upwards [hnear,hUne] with t ht hUt
  obtain ⟨hqt,hqS,_,hvt⟩ := geodesicChartVelocity F C γ hγ t ht
  have hq : HasDerivAt q (v t) t := (hqS.differentiableAt (by simp)).hasDerivAt
  have hv : HasDerivAt v ((-2:ℝ) • spray L (q t) (v t)) t := by
    have hd : ContDiffAt ℝ ∞ v t := (hqS.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
    have he : deriv v t = (-2:ℝ) • spray L (q t) (v t) := hγ.2.2 C t ht
    rw [←he]
    exact (hd.differentiableAt (by simp)).hasDerivAt
  obtain ⟨a,ha⟩ := actualScalarNormalOperatorAlongGeodesic F C q v t hqt hvt hq hv
    (Or.inr (hflag.2 C (q t) (v t) hqt hvt))
  have hvv := actualChartMatrixPositive F C (q t) (v t) (v t) hqt hvt hvt
  have hnormal : bilinear (G t) (v t) (U t)=0 :=
    normalProjectionActual (G t) (v t) u0 (ne_of_gt hvv)
  have hR := ha (U t) hnormal
  have hp := actualChartMatrixPositive F C (q t) (v t) (U t) hqt hvt hUt
  have hka : κ t=a := by
    change bilinear (G t) (matrixAct (R t) (U t)) (U t)/bilinear (G t) (U t) (U t)=a
    rw [hR,bilinearSmulFirst]
    exact mul_div_cancel_right₀ _ (ne_of_gt hp)
  intro u hu
  rw [hka]
  exact ha u hu

end
end HomogeneousRanders
