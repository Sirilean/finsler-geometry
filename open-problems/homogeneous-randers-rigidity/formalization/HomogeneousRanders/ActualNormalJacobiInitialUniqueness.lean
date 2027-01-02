import HomogeneousRanders.ActualLinearVariationalUniqueness
import HomogeneousRanders.ActualAngularJacobiNormalField
import HomogeneousRanders.ActualArbitraryIsometryJacobi

/-! Uniqueness of the *original* all-chart normal Jacobi field,
not merely a scalar Jacobi ansatz. The coordinate phase difference
solves the true linearized spray equation. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped ContDiff

theorem actualNormalJacobiLocalPhaseODE {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (γ J : ℝ→Vec ι)
    (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J)
    (t : ℝ) (ht : γ t∈C.X '' C.U) :
    let q := fun r=>C.Y (γ r)
    let j := fun r=>fderiv ℝ C.Y (γ r) (J r)
    let L := chartEnergy F C
    HasDerivAt (fun r=>(j r,deriv j r))
      ((fderiv ℝ (actualChartPhaseField L) (q t,deriv q t)) (j t,deriv j t)) t := by
  let q := fun r=>C.Y (γ r)
  let j := fun r=>fderiv ℝ C.Y (γ r) (J r)
  let L := chartEnergy F C
  have hq := geodesicChartVelocity F C γ hγ t ht
  have hj := actualChartJacobiSmooth F C γ J hγ hJ t ht
  have h1 := (hj.differentiableAt (by simp)).hasDerivAt
  have hjd : ContDiffAt ℝ ∞ (deriv j) t := (hj.fderiv_right (m:=∞) (by simp)).clm_apply (contDiffAt_const (c:=(1:ℝ)))
  have h2 := (hjd.differentiableAt (by simp)).hasDerivAt
  change HasDerivAt (fun r=>(j r,deriv j r)) ((fderiv ℝ (actualChartPhaseField L) (q t,deriv q t)) (j t,deriv j t)) t
  rw [actualChartPhaseFieldDerivative L (q t) (deriv q t) (j t) (deriv j t)
    ((actualCanonicalSpraySmooth F C (q t) (deriv q t) hq.1 hq.2.2.2).differentiableAt (by simp)),
    ←hJ.2.2 C t ht]
  exact h1.prodMk h2

theorem actualNormalJacobiChartIntervalUnique {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (γ J K : ℝ→Vec ι)
    (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J) (hK : NormalJacobi n F γ K)
    (a b r : ℝ) (hr : r∈Icc a b) (hC : ∀ t∈Icc a b,γ t∈C.X '' C.U)
    (h0 : J r=K r) (h1 : deriv J r=deriv K r) :
    ∀ t∈Icc a b,J t=K t := by
  let q := fun s=>C.Y (γ s)
  let j := fun s=>fderiv ℝ C.Y (γ s) (J s)
  let k := fun s=>fderiv ℝ C.Y (γ s) (K s)
  let L := chartEnergy F C
  let A := fun s=>fderiv ℝ (actualChartPhaseField L) (q s,deriv q s)
  have hA : ContinuousOn A (Icc a b) := by
    intro t ht
    have hq := geodesicChartVelocity F C γ hγ t (hC t ht)
    have hqd : ContDiffAt ℝ ∞ (deriv q) t := (hq.2.1.fderiv_right (m:=∞) (by simp)).clm_apply (contDiffAt_const (c:=(1:ℝ)))
    have hP := hq.2.1.prodMk hqd
    have hG := actualCanonicalSpraySmooth F C (q t) (deriv q t) hq.1 hq.2.2.2
    have hB : ContDiffAt ℝ ∞ (actualChartPhaseField L) (q t,deriv q t) :=
      contDiffAt_snd.prodMk (hG.const_smul (-2:ℝ))
    exact ((hB.fderiv_right (m:=∞) (by simp)).comp t hP).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hA.norm
  let B := max M 0
  have hB : ∀ t∈Icc a b,‖A t‖≤B :=
    fun t ht=>(hM ⟨t,ht,rfl⟩).trans (le_max_left _ _)
  have hjk : (j r,deriv j r)=(k r,deriv k r) := by
    apply Prod.ext
    · simp [j,k,h0]
    · have hY := (C.smoothY.contDiffAt (C.YdomainOpen.mem_nhds (C.imageInYdomain (hC r hr)))).fderiv_right (m:=∞) (by simp)
      have hD := (hY.comp r hγ.1.contDiffAt).differentiableAt (by simp)
      have hJd := hD.hasDerivAt.clm_apply (hJ.1.differentiable (by simp) r).hasDerivAt
      have hKd := hD.hasDerivAt.clm_apply (hK.1.differentiable (by simp) r).hasDerivAt
      have hJr : deriv j r = _ := hJd.deriv
      have hKr : deriv k r = _ := hKd.deriv
      change deriv j r = deriv k r
      rw [hJr,hKr,h0,h1]
  have hEq := actualLinearVariationUniqueOnInterval A (fun s=>(j s,deriv j s))
    (fun s=>(k s,deriv k s)) a b r B hr (le_max_right _ _) hB
    (fun t ht=>actualNormalJacobiLocalPhaseODE F C γ J hγ hJ t (hC t ht))
    (fun t ht=>actualNormalJacobiLocalPhaseODE F C γ K hγ hK t (hC t ht)) hjk
  intro t ht
  have hq := geodesicChartVelocity F C γ hγ t (hC t ht)
  have hx : C.X (q t)=γ t := C.rightInverse _ (hC t ht)
  have hJt : Tangent (C.X (q t)) (J t) := hx.symm ▸ (hJ.2.1 t).1
  have hKt : Tangent (C.X (q t)) (K t) := hx.symm ▸ (hK.2.1 t).1
  have hjt := chartDifferentialInverseOnTangent C _ (J t) hq.1 hJt
  have hkt := chartDifferentialInverseOnTangent C _ (K t) hq.1 hKt
  rw [hx] at hjt hkt
  exact hjt.symm.trans ((congrArg (fun w=>fderiv ℝ C.X (q t) w)
    (congrArg Prod.fst (hEq t ht))).trans hkt)

theorem actualNormalJacobiInitialUnique {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hAtlas : HasAtlas (ι:=ι) n) (γ J K : ℝ→Vec ι)
    (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J) (hK : NormalJacobi n F γ K)
    (r : ℝ) (h0 : J r=K r) (h1 : deriv J r=deriv K r) :
    J=K := by
  let S := {t : ℝ | J t=K t ∧ deriv J t=deriv K t}
  have hc : IsClosed S := (isClosed_eq hJ.1.continuous hK.1.continuous).inter
    (isClosed_eq (hJ.1.continuous_deriv (by simp)) (hK.1.continuous_deriv (by simp)))
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨C,q,hq,hx⟩ := hAtlas (γ t) (hγ.2.1 t).1
    obtain ⟨V,hV,himage⟩ := C.relativelyOpen
    have htV : γ t∈V := by
      have h : γ t∈C.X '' C.U := ⟨q,hq,hx⟩
      rw [himage] at h; exact h.1
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp
      (hγ.1.continuous.continuousAt.eventually (hV.mem_nhds htV))
    let a := t-ε/2
    let b := t+ε/2
    have htI : t∈Ioo a b := ⟨by dsimp [a];linarith,by dsimp [b];linarith⟩
    have hC : ∀ s∈Icc a b,γ s∈C.X '' C.U := by
      intro s hs
      rw [himage]
      refine ⟨hball ?_,(hγ.2.1 s).1⟩
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      dsimp [a,b] at hs
      exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have he := actualNormalJacobiChartIntervalUnique F C γ J K hγ hJ hK a b t
      ⟨htI.1.le,htI.2.le⟩ hC ht.1 ht.2
    apply Filter.mem_of_superset (Ioo_mem_nhds htI.1 htI.2)
    intro s hs
    have hev : J=ᶠ[nhds s] K := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with p hp
      exact he p ⟨hp.1.le,hp.2.le⟩
    exact ⟨hev.eq_of_nhds,hev.deriv_eq⟩
  have hu : S=univ := IsClopen.eq_univ ⟨hc,ho⟩ ⟨r,h0,h1⟩
  funext t
  exact (show t∈S by rw [hu];exact mem_univ _).1

end
end HomogeneousRanders
