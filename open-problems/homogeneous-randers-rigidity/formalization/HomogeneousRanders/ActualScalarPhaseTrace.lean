import HomogeneousRanders.ActualGlobalScalarGeneral
import HomogeneousRanders.CanonicalRadialCurvature
import HomogeneousRanders.MixedMatrixInvertibility
import HomogeneousRanders.ActualUnitFlowFamilyPack
/-! The intrinsic scalar flag coefficient is the trace of the canonical
curvature divided by n-1 on the unit locus. This supplies a smooth
local ambient representative without choosing a global normal frame. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators
open Filter Topology Set

theorem scalarNormalTrace {n : ℕ} (G R : Matrix (Fin n) (Fin n) ℝ)
    (v : Vec (Fin n)) (κ : ℝ) (hvv : bilinear G v v≠0)
    (hr : matrixAct R v=0)
    (hn : ∀ u,bilinear G v u=0 → matrixAct R u=κ • u) :
    ∑ i,R i i=((n:ℝ)-1)*κ := by
  let a := fun i : Fin n=>bilinear G v (localBasis i)/bilinear G v v
  have hN : ∀ i, bilinear G v (localBasis i-a i • v)=0 := by
    intro i
    rw [sub_eq_add_neg,bilinearAddSecond,←neg_smul,bilinearSmulSecondActual]
    unfold a
    field_simp [hvv]
    ring
  have hR : ∀ i, R i i=κ*(1-a i*v i) := by
    intro i
    have h := congrFun (hn _ (hN i)) i
    rw [matrixActSubVector,matrixActSmulVector,hr,smul_zero,sub_zero] at h
    simpa [matrixAct,localBasis,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_ite] using h
  have hsum : ∑ i,a i*v i=1 := by
    have hv : ∑ i,v i*bilinear G v (localBasis i)=bilinear G v v := by
      unfold bilinear localBasis
      simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have h : ∑ i,a i*v i=(∑ i,v i*bilinear G v (localBasis i))/bilinear G v v := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      unfold a
      ring
    rw [h,hv,div_self hvv]
  rw [show (∑ i,R i i)=∑ i,κ*(1-a i*v i) from Finset.sum_congr rfl (fun i hi=>hR i)]
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,hsum]
  simp
  ring

def actualChartScalarTrace {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (z : Vec ι×Vec ι) : ℝ :=
  (∑ i, curvatureMatrix (chartEnergy F C) (C.Y z.1)
    (fderiv ℝ C.Y z.1 z.2) i i)/((n:ℝ)-1)

theorem actualChartScalarTraceAtGeodesic {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hflag : ScalarFlag n F) (hn : 2≤n)
    (C : SphereChart ι n) (γ : ℝ→Vec ι) (hγ : UnitGeodesic n F γ)
    (t : ℝ) (ht : γ t∈C.X '' C.U) :
    actualChartScalarTrace F C (γ t,deriv γ t)=actualGlobalScalarGeneral F hflag hn γ hγ t := by
  let q := fun r=>C.Y (γ r)
  let v := deriv q
  let L := chartEnergy F C
  obtain ⟨hqt,hqs,_,hvt⟩ := geodesicChartVelocity F C γ hγ t ht
  have hq : HasDerivAt q (v t) t := (hqs.differentiableAt (by simp)).hasDerivAt
  have hv : HasDerivAt v ((-2:ℝ) • spray L (q t) (v t)) t := by
    have hvs : ContDiffAt ℝ ∞ v t := (hqs.fderiv_right (by simp)).clm_apply (contDiffAt_const (c:=(1:ℝ)))
    have hd := (hvs.differentiableAt (by simp)).hasDerivAt
    unfold v q at hd
    rw [hγ.2.2 C t ht] at hd
    exact hd
  have hvv := actualChartMatrixPositive F C (q t) (v t) (v t) hqt hvt hvt
  have hr := actualCanonicalRadialCurvatureAlongGeodesic F C q v t hqt hvt hq hv
  have hs := actualGlobalScalarNormalOperatorGeneral F hflag hn γ hγ C t ht
  have htrace := scalarNormalTrace _ _ _ _ (ne_of_gt hvv) hr hs
  have hY := (C.smoothY.contDiffAt (C.YdomainOpen.mem_nhds (C.imageInYdomain ht))).differentiableAt (by simp)
  have hvY : v t=fderiv ℝ C.Y (γ t) (deriv γ t) :=
    (hY.hasFDerivAt.comp_hasDerivAt t (hγ.1.differentiable (by simp) t).hasDerivAt).deriv
  unfold actualChartScalarTrace
  change (∑ i,curvatureMatrix L (q t) (fderiv ℝ C.Y (γ t) (deriv γ t)) i i)/((n:ℝ)-1)=_
  rw [←hvY,htrace]
  have hnr : (2:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  have hd : (n:ℝ)-1≠0 := by linarith
  field_simp [hd]

theorem actualChartScalarTraceSmooth {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (z : Vec ι×Vec ι)
    (hq : C.Y z.1∈C.U) (hv : fderiv ℝ C.Y z.1 z.2≠0)
    (hY : z.1∈C.Ydomain) :
    ContDiffAt ℝ ∞ (actualChartScalarTrace F C) z := by
  have hy := C.smoothY.contDiffAt (C.YdomainOpen.mem_nhds hY)
  have hc : ContDiffAt ℝ ∞
      (fun w : Vec ι×Vec ι=>(C.Y w.1,fderiv ℝ C.Y w.1 w.2)) z :=
    (hy.comp z contDiffAt_fst).prodMk
      (((hy.fderiv_right (by simp)).comp z contDiffAt_fst).clm_apply contDiffAt_snd)
  unfold actualChartScalarTrace
  exact (ContDiffAt.sum (fun i hi=>
    (actualCurvatureEntriesSmooth F C (C.Y z.1) (fderiv ℝ C.Y z.1 z.2) hq hv i i).comp z hc)).div_const _

theorem chartScalarOpenLocal {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n) (z : Vec ι × Vec ι)
    (hz : z∈finslerUnitTangentLocus F) (hc : z.1∈C.X '' C.U) :
    ∀ᶠ w in nhds z, ContDiffAt ℝ ∞ (actualChartScalarTrace F C) w ∧
      (w∈finslerUnitTangentLocus F → w.1∈C.X '' C.U) := by
  have ht := hc
  let q := C.Y z.1
  let v := fderiv ℝ C.Y z.1 z.2
  have hq : q∈C.U := chartInverseInDomain C _ ht
  have hbase : C.X q=z.1 := C.rightInverse _ ht
  have htan : Tangent (C.X q) z.2 := by rw [hbase]; exact hz.2.1
  have hne : z.2≠0 := by
    intro h
    have hunit := hz.2.2
    rw [h,F.zero _ hz.1] at hunit
    norm_num at hunit
  have hlift : fderiv ℝ C.X q v=z.2 := by
    change fderiv ℝ C.X q (fderiv ℝ C.Y z.1 z.2)=z.2
    rw [←hbase]
    exact chartDifferentialInverseOnTangent C q z.2 hq htan
  have hv : v≠0 := by intro h; rw [h,map_zero] at hlift; exact hne hlift.symm
  have hY := C.smoothY.contDiffAt (C.YdomainOpen.mem_nhds (C.imageInYdomain ht))
  have hqS : ContDiffAt ℝ ∞ (fun p : Vec ι × Vec ι => C.Y p.1) z :=
    hY.comp z contDiffAt_fst
  have hvS : ContDiffAt ℝ ∞ (fun p : Vec ι × Vec ι => fderiv ℝ C.Y p.1 p.2) z :=
    ((hY.fderiv_right (by simp)).comp z contDiffAt_fst).clm_apply contDiffAt_snd
  obtain ⟨W,hW,himage⟩ := C.relativelyOpen
  have hzw : z.1∈W := by rw [himage] at hc; exact hc.1
  filter_upwards [continuous_fst.continuousAt.eventually (hW.mem_nhds hzw),
    continuous_fst.continuousAt.eventually (C.YdomainOpen.mem_nhds (C.imageInYdomain ht)),
    hqS.continuousAt.eventually (C.openU.mem_nhds hq),
    hvS.continuousAt.eventually_ne hv] with w hw hy hqw hvw
  refine ⟨actualChartScalarTraceSmooth F C w hqw hvw hy, ?_⟩
  intro hwt
  rw [himage]
  exact ⟨hw,hwt.1⟩
end
end HomogeneousRanders
