import HomogeneousRanders.ActualJacobiTensorEndpointBounds

/-! Apply the exact Riccati square completion to the original
sine test fields. The positive square has a continuous extension
by zero at both singular endpoints. This is justified by
the proven Jacobi tensor slope limits, not an assumed integrability. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set MeasureTheory
open scoped BigOperators Interval

theorem actualContinuousInteriorZeroExtension (f : ℝ→ℝ) (T : ℝ) (hT : 0<T)
    (hf : ∀ t∈Ioo 0 T,ContinuousAt f t)
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (h1 : Tendsto f (nhdsWithin T (Iio T)) (nhds 0)) :
    ContinuousOn (fun t=>if t∈Ioo 0 T then f t else 0) (Icc 0 T) := by
  let q := fun t=>if t∈Ioo 0 T then f t else 0
  have _h := hT.ne'
  have hEnd : ∀ a, (a=0∨a=T)→
      Tendsto f (nhdsWithin a (Ioo 0 T)) (nhds 0) := by
    intro a ha
    rcases ha with rfl|rfl
    · exact h0.mono_left (nhdsWithin_mono _ (fun t ht=>ht.1))
    · exact h1.mono_left (nhdsWithin_mono _ (fun t ht=>ht.2))
  intro t ht
  by_cases hh : t∈Ioo 0 T
  · have he : q=ᶠ[nhds t] f := by filter_upwards [isOpen_Ioo.mem_nhds hh] with r hr;exact if_pos hr
    exact ((hf t hh).congr_of_eventuallyEq he).continuousWithinAt
  have ha : t=0∨t=T := by
    by_contra hn
    push_neg at hn
    exact hh ⟨lt_of_le_of_ne ht.1 hn.1.symm,lt_of_le_of_ne ht.2 hn.2⟩
  have hqt : q t=0 := if_neg hh
  have hInterior : ContinuousWithinAt q (Ioo 0 T) t := by
    unfold ContinuousWithinAt
    rw [hqt]
    apply (hEnd t ha).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (if_pos hr).symm
  have hExterior : ContinuousWithinAt q (Icc 0 T\Ioo 0 T) t := by
    apply (show ContinuousWithinAt (fun _ : ℝ => (0:ℝ)) (Icc 0 T\Ioo 0 T) t from continuousWithinAt_const).congr
    · intro r hr; exact if_neg hr.2
    · exact hqt
  have heq : Icc (0:ℝ) T=Ioo 0 T∪(Icc 0 T\Ioo 0 T) := by
    ext r
    constructor
    · intro hr
      by_cases h : r∈Ioo 0 T
      · exact Or.inl h
      · exact Or.inr ⟨hr,h⟩
    · rintro (h|h)
      · exact ⟨h.1.le,h.2.le⟩
      · exact h.1
  rw [heq]
  exact hInterior.union hExterior

theorem actualSineIndexInequality {k : ℕ}
    (Y V R : ℝ→Matrix (Fin k) (Fin k) ℝ)
    (hY : ∀ t∈Icc 0 Real.pi,∀ i j,HasDerivAt (fun r=>Y r i j) (V t i j) t)
    (hV : ∀ t∈Ioo 0 Real.pi,∀ i j,HasDerivAt (fun r=>V r i j) ((-R t*Y t) i j) t)
    (hVc : ∀ i j,ContinuousOn (fun r=>V r i j) (Icc 0 Real.pi))
    (hRc : ∀ i j,ContinuousOn (fun r=>R r i j) (Icc 0 Real.pi))
    (hR : ∀ t∈Ioo 0 Real.pi,(R t).transpose=R t)
    (hY0 : Y 0=0) (hYT : Y Real.pi=0) (hV0 : (V 0).det≠0) (hVT : (V Real.pi).det≠0)
    (hdet : ∀ t∈Ioo 0 Real.pi,(Y t).det≠0)
    (e : Vec (Fin k)) :
    let f := fun t=>Real.sin t • e
    let fd := fun t=>Real.cos t • e
    let B := fun t=>V t*(Y t)⁻¹
    let I := fun t=>dot (fd t) (fd t)-dot (matrixAct (R t) (f t)) (f t)
    let Q := fun t=>dot (fd t-matrixAct (B t) (f t)) (fd t-matrixAct (B t) (f t))
    (∫ t in 0..Real.pi,I t)=∫ t in 0..Real.pi,Q t ∧
      (0≤∫ t in 0..Real.pi,I t) ∧ IntervalIntegrable Q volume 0 Real.pi := by
  let f := fun t=>Real.sin t • e
  let fd := fun t=>Real.cos t • e
  let B := fun t=>V t*(Y t)⁻¹
  let I := fun t=>dot (fd t) (fd t)-dot (matrixAct (R t) (f t)) (f t)
  let Q := fun t=>dot (fd t-matrixAct (B t) (f t)) (fd t-matrixAct (B t) (f t))
  have hYc : ∀ i j,ContinuousOn (fun t=>Y t i j) (Icc 0 Real.pi) :=
    fun i j t ht=>(hY t ht i j).continuousAt.continuousWithinAt
  have hW := actualJacobiWronskianZero Real.pi Real.pi_pos Y V R
    (fun t ht=>hY t ⟨ht.1.le,ht.2.le⟩) hV hYc hVc hR hY0
  have hBd : ∀ t∈Ioo 0 Real.pi,∀ i j,HasDerivAt (fun r=>B r i j) ((-B t*B t-R t) i j) t :=
    fun t ht=>actualJacobiRiccatiDerivative Y V R t (hdet t ht) (hY t ⟨ht.1.le,ht.2.le⟩) (hV t ht)
  have hSym : ∀ t∈Ioo 0 Real.pi,(B t).transpose=B t := fun t ht=>
    actualJacobiRiccatiSymmetric (Y t) (V t) (hdet t ht) (hW t ⟨ht.1.le,ht.2.le⟩)
  have hV0c : ∀ i j,Tendsto (fun t=>V t i j) (nhdsWithin 0 (Ioi 0)) (nhds (V 0 i j)) := by
    intro i j
    have h := hVc i j 0 ⟨le_rfl,Real.pi_pos.le⟩
    have hn : Icc (0:ℝ) Real.pi∈nhdsWithin 0 (Ioi 0) := by
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds Real.pi_pos)] with t ht1 ht2
      exact ⟨ht1.le,ht2.le⟩
    exact h.tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hn))
  have hVTc : ∀ i j,Tendsto (fun t=>V t i j) (nhdsWithin Real.pi (Iio Real.pi)) (nhds (V Real.pi i j)) := by
    intro i j
    have h := hVc i j Real.pi ⟨Real.pi_pos.le,le_rfl⟩
    have hn : Icc (0:ℝ) Real.pi∈nhdsWithin Real.pi (Iio Real.pi) := by
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds Real.pi_pos)] with t ht1 ht2
      exact ⟨ht2.le,ht1.le⟩
    exact h.tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hn))
  have hY0det : ∀ᶠ t in nhdsWithin 0 (Ioi 0),(Y t).det≠0 := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds Real.pi_pos)] with t h1 h2
    exact hdet t ⟨h1,h2⟩
  have hYTdet : ∀ᶠ t in nhdsWithin Real.pi (Iio Real.pi),(Y t).det≠0 := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds Real.pi_pos)] with t h1 h2
    exact hdet t ⟨h2,h1⟩
  have hLeft := actualJacobiSineEndpoint Y V 0 (Ioi 0) (by simp) hY0 hV0
    (hY 0 ⟨le_rfl,Real.pi_pos.le⟩) hV0c hY0det Real.sin_zero e
  have hRight := actualJacobiSineEndpoint Y V Real.pi (Iio Real.pi) (by simp) hYT hVT
    (hY Real.pi ⟨Real.pi_pos.le,le_rfl⟩) hVTc hYTdet Real.sin_pi e
  have hQ0 : Tendsto Q (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hc := (Real.continuous_cos.smul (continuous_const : Continuous (fun _ : ℝ=>e))).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))
    have h := hc.sub hLeft
    have hdot : Continuous (fun x : Vec (Fin k)=>dot x x) := selfDotContinuous
    simpa [Function.comp_def,Q,fd,B,f,dot] using hdot.continuousAt.tendsto.comp h
  have hQT : Tendsto Q (nhdsWithin Real.pi (Iio Real.pi)) (nhds 0) := by
    have hc := (Real.continuous_cos.smul (continuous_const : Continuous (fun _ : ℝ=>e))).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := Real.pi) (s := Iio Real.pi))
    have h := hc.sub hRight
    have hdot : Continuous (fun x : Vec (Fin k)=>dot x x) := selfDotContinuous
    simpa [Function.comp_def,Q,fd,B,f,dot] using hdot.continuousAt.tendsto.comp h
  have hQc : ∀ t∈Ioo 0 Real.pi,ContinuousAt Q t := by
    intro t ht
    have hBc : ∀ i j,ContinuousAt (fun r=>B r i j) t := fun i j=>(hBd t ht i j).continuousAt
    unfold Q fd f matrixAct dot
    fun_prop
  let Qbar := fun t=>if t∈Ioo 0 Real.pi then Q t else 0
  have hQbar : ContinuousOn Qbar (Icc 0 Real.pi) :=
    actualContinuousInteriorZeroExtension Q Real.pi Real.pi_pos hQc hQ0 hQT
  have hInt2 : IntervalIntegrable Q volume 0 Real.pi := by
    have hi := hQbar.intervalIntegrable_of_Icc Real.pi_pos.le (μ := volume)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le] at hi ⊢
    apply hi.congr_fun _ measurableSet_Ioo
    intro t ht
    exact if_pos ht
  have hIc : ContinuousOn I (Icc 0 Real.pi) := by unfold I fd f matrixAct dot;fun_prop
  have hInt1 : IntervalIntegrable I volume 0 Real.pi := hIc.intervalIntegrable_of_Icc Real.pi_pos.le
  have hF : ∀ t∈Ioo 0 Real.pi,HasDerivAt f (fd t) t := fun t _=>
    (Real.hasDerivAt_sin t).smul_const e
  have hRic : ∀ t∈Ioo 0 Real.pi,-B t*B t-R t+B t*B t+R t=0 := by
    intro t _
    rw [neg_mul]
    abel
  have hL := actualSineBoundaryFlux Y V 0 (Ioi 0) (by simp) hY0 hV0
    (hY 0 ⟨le_rfl,Real.pi_pos.le⟩) hV0c hY0det Real.sin_zero e
  have hR' := actualSineBoundaryFlux Y V Real.pi (Iio Real.pi) (by simp) hYT hVT
    (hY Real.pi ⟨Real.pi_pos.le,le_rfl⟩) hVTc hYTdet Real.sin_pi e
  have hh := actualRiccatiIndexNonnegative Real.pi Real.pi_pos B R (fun t=>-B t*B t-R t)
    f fd hBd hF hSym hRic hInt1 hInt2 hL hR'
  exact ⟨hh.1,hh.2,hInt2⟩

end
end HomogeneousRanders
