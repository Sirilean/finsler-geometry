import HomogeneousRanders.ActualParallelJacobiEquation

/-! Sum the genuine sine test fields. Equality implies, through
the actual nonnegative Riccati square completion, that B is
cot(t)I on the interior. Differentiation then gives curvature I.
This replaces the abstract index-form polarization step with
an exact constructive matrix argument. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set MeasureTheory
open scoped BigOperators Interval

theorem actualNonnegativeContinuousIntegralZeroInterior (f : ℝ→ℝ)
    (T : ℝ) (hT : 0<T)
    (hInt : IntervalIntegrable f volume 0 T)
    (hpos : ∀ t,0≤f t)
    (hc : ∀ t∈Ioo 0 T,ContinuousAt f t)
    (hzero : (∫ t in 0..T,f t)=0) :
    ∀ t∈Ioo 0 T,f t=0 := by
  intro t ht
  by_contra ht0
  have hft : 0<f t := lt_of_le_of_ne (hpos t) (Ne.symm ht0)
  have hnear := (hc t ht).eventually (lt_mem_nhds hft)
  obtain ⟨δ,hδ,hne⟩ := Metric.eventually_nhds_iff.mp hnear
  let ε := min (δ/2) (min (t/2) ((T-t)/2))
  have hε : 0<ε := lt_min (by linarith) (lt_min (by linarith [ht.1]) (by linarith [ht.2]))
  have hs : Ioo (t-ε) (t+ε) ⊆ Function.support f∩Ioc 0 T := by
    intro r hr
    have hεd : ε≤δ/2 := min_le_left _ _
    have hεl : ε≤t/2 := (min_le_right _ _).trans (min_le_left _ _)
    have hεr : ε≤(T-t)/2 := (min_le_right _ _).trans (min_le_right _ _)
    have hh : 0<f r := hne (by rw [Real.dist_eq,abs_lt];constructor <;> linarith [hr.1,hr.2])
    exact ⟨hh.ne',⟨by linarith [hr.1,ht.1],by linarith [hr.2,ht.2]⟩⟩
  have hVol : 0<(volume : Measure ℝ) (Ioo (t-ε) (t+ε)) := by rw [Real.volume_Ioo];exact ENNReal.ofReal_pos.mpr (by linarith)
  have hp := (intervalIntegral.integral_pos_iff_support_of_nonneg_ae (ae_of_all _ hpos) hInt).mpr
    ⟨hT,hVol.trans_le (measure_mono hs)⟩
  rw [hzero] at hp
  exact (lt_irrefl 0 hp)

theorem actualSineTraceInequality {k : ℕ}
    (Y V R : ℝ→Matrix (Fin k) (Fin k) ℝ)
    (hY : ∀ t∈Icc 0 Real.pi,∀ i j,HasDerivAt (fun r=>Y r i j) (V t i j) t)
    (hV : ∀ t∈Ioo 0 Real.pi,∀ i j,HasDerivAt (fun r=>V r i j) ((-R t*Y t) i j) t)
    (hVc : ∀ i j,ContinuousOn (fun r=>V r i j) (Icc 0 Real.pi))
    (hRc : ∀ i j,ContinuousOn (fun r=>R r i j) (Icc 0 Real.pi))
    (hR : ∀ t∈Ioo 0 Real.pi,(R t).transpose=R t)
    (hY0 : Y 0=0) (hYT : Y Real.pi=0) (hV0 : (V 0).det≠0) (hVT : (V Real.pi).det≠0)
    (hdet : ∀ t∈Ioo 0 Real.pi,(Y t).det≠0) :
    let I := fun t=>(k:ℝ)*Real.cos t^2-(∑ i,R t i i)*Real.sin t^2
    (0≤∫ t in 0..Real.pi,I t) ∧
      ((∫ t in 0..Real.pi,I t)=0→∀ t∈Ioo 0 Real.pi,R t=1) := by
  let I := fun t=>(k:ℝ)*Real.cos t^2-(∑ i,R t i i)*Real.sin t^2
  let B := fun t=>V t*(Y t)⁻¹
  let f := fun (i : Fin k) t=>Real.sin t • localBasis i
  let fd := fun (i : Fin k) t=>Real.cos t • localBasis i
  let L := fun (i : Fin k) t=>dot (fd i t) (fd i t)-dot (matrixAct (R t) (f i t)) (f i t)
  let Q := fun (i : Fin k) t=>dot (fd i t-matrixAct (B t) (f i t)) (fd i t-matrixAct (B t) (f i t))
  have hLocal : ∀ i,(∫ t in 0..Real.pi,L i t)=∫ t in 0..Real.pi,Q i t ∧
      (0≤∫ t in 0..Real.pi,L i t) ∧ IntervalIntegrable (Q i) volume 0 Real.pi := fun i=>
    actualSineIndexInequality Y V R hY hV hVc hRc hR hY0 hYT hV0 hVT hdet (localBasis i)
  have hL : ∀ i,IntervalIntegrable (L i) volume 0 Real.pi := by
    intro i
    have hc : ContinuousOn (L i) (Icc 0 Real.pi) := by unfold L f fd dot matrixAct;fun_prop
    exact hc.intervalIntegrable_of_Icc Real.pi_pos.le
  have hEach : ∀ i t,L i t=Real.cos t^2-R t i i*Real.sin t^2 := by
    intro i t
    unfold L f fd
    rw [dotSmulLeft,dotSmulRight,matrixActSmulVector,dotSmulLeft,dotSmulRight,
      show dot (localBasis i) (localBasis i)=1 from by simp [dot,localBasis] ]
    have he : dot (matrixAct (R t) (localBasis i)) (localBasis i)=R t i i := by
      simp [dot,matrixAct,localBasis,mul_ite]
    rw [he]
    ring
  have hSum : ∀ t,I t=∑ i,L i t := by
    intro t
    unfold I
    simp_rw [hEach,Finset.sum_sub_distrib]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.sum_mul]
  have hInt : (∫ t in 0..Real.pi,I t)=∑ i,∫ t in 0..Real.pi,L i t := by
    simp_rw [hSum]
    exact intervalIntegral.integral_finset_sum (fun i _=>hL i)
  refine ⟨?_,?_⟩
  · rw [hInt];exact Finset.sum_nonneg (fun i _=>(hLocal i).2.1)
  intro hzero t ht
  have hB : ∀ r∈Ioo 0 Real.pi,∀ i j,HasDerivAt (fun s=>B s i j) ((-B r*B r-R r) i j) r :=
    fun r hr=>actualJacobiRiccatiDerivative Y V R r (hdet r hr) (hY r ⟨hr.1.le,hr.2.le⟩) (hV r hr)
  have hQzero : ∀ i,∫ r in 0..Real.pi,Q i r=0 := by
    intro i
    have hh : ∑ j,∫ r in 0..Real.pi,L j r=0 := hInt.symm.trans hzero
    have hi : 0≤∫ r in 0..Real.pi,L i r := (hLocal i).2.1
    have hle := Finset.single_le_sum (fun j _=>(hLocal j).2.1) (Finset.mem_univ i)
    rw [hh] at hle
    exact (hLocal i).1.symm.trans (le_antisymm hle hi)
  have hQpos : ∀ i r,0≤Q i r := fun i r=>roundDotSelfNonneg _
  have hQc : ∀ i r,r∈Ioo 0 Real.pi→ContinuousAt (Q i) r := by
    intro i r hr
    have hb : ∀ a b,ContinuousAt (fun s=>B s a b) r := fun a b=>(hB r hr a b).continuousAt
    unfold Q f fd dot matrixAct
    fun_prop
  have hQ : ∀ i r,r∈Ioo 0 Real.pi→Q i r=0 := fun i=>
    actualNonnegativeContinuousIntegralZeroInterior (Q i) Real.pi Real.pi_pos (hLocal i).2.2
      (hQpos i) (fun r hr=>hQc i r hr) (hQzero i)
  have hBscalar : ∀ r∈Ioo 0 Real.pi,B r=(Real.cos r/Real.sin r) • (1:Matrix (Fin k) (Fin k) ℝ) := by
    intro r hr
    have hs : 0<Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr.1 hr.2
    apply actualMatrixEqualityFromAction
    intro v
    have he : ∀ i,matrixAct (B r) (localBasis i)=(Real.cos r/Real.sin r) • localBasis i := by
      intro i
      have hz := roundDotSelfZero _ (hQ i r hr)
      unfold fd f at hz
      rw [matrixActSmulVector] at hz
      have hv : Real.cos r • localBasis i=Real.sin r • matrixAct (B r) (localBasis i) := sub_eq_zero.mp hz
      rw [←show (Real.sin r)⁻¹ • (Real.sin r • matrixAct (B r) (localBasis i))=matrixAct (B r) (localBasis i) by
        rw [smul_smul,inv_mul_cancel₀ hs.ne',one_smul],←hv,smul_smul]
      rw [div_eq_mul_inv,mul_comm]
    have hM : ∀ i j,B r i j=(Real.cos r/Real.sin r)*(if i=j then 1 else 0) := by
      intro i j
      have h := congrFun (he j) i
      simpa [matrixAct,localBasis,mul_ite,Finset.sum_ite_eq',Pi.smul_apply,smul_eq_mul] using h
    have hEq : B r=(Real.cos r/Real.sin r) • (1:Matrix (Fin k) (Fin k) ℝ) := by
      ext i j;simpa [Matrix.one_apply,Matrix.smul_apply,smul_eq_mul] using hM i j
    rw [hEq]
  have htSin : 0<Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hcot : HasDerivAt (fun r=>Real.cos r/Real.sin r) (-1/(Real.sin t)^2) t := by
    have h := (Real.hasDerivAt_cos t).div (Real.hasDerivAt_sin t) htSin.ne'
    convert h using 1
    field_simp [htSin.ne']
    nlinarith [Real.sin_sq_add_cos_sq t]
  ext i j
  have he : (fun r=>B r i j)=ᶠ[nhds t]
      (fun r=>(Real.cos r/Real.sin r)*(if i=j then 1 else 0)) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    have hh := congrFun (congrFun (hBscalar r hr) i) j
    simpa [Matrix.one_apply,Matrix.smul_apply,smul_eq_mul] using hh
  have hh := (hB t ht i j).unique ((hcot.mul_const (if i=j then 1 else 0)).congr_of_eventuallyEq he)
  have hSq : B t*B t=(Real.cos t/Real.sin t)^2 • (1:Matrix (Fin k) (Fin k) ℝ) := by
    rw [hBscalar t ht,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul]
    simp [pow_two]
  have hNeg : -B t*B t= -(B t*B t) := by rw [neg_mul]
  rw [hNeg,hSq] at hh
  simp only [Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] at hh ⊢
  by_cases hij : i=j <;> simp [hij] at hh ⊢
  · field_simp [htSin.ne'] at hh
    apply mul_left_cancel₀ (pow_ne_zero 2 htSin.ne')
    linarith [Real.sin_sq_add_cos_sq t]
  · linarith

end
end HomogeneousRanders
