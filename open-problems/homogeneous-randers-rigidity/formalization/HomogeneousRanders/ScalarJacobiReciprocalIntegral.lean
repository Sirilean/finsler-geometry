import HomogeneousRanders.ReciprocalAreaEstimate
import HomogeneousRanders.ScalarJacobiFundamental

/-! Variable-curvature reciprocal integral without introducing a
multivalued phase coordinate. A scalar Jacobi fundamental pair
with Wronskian 1 and first positive zero of g yields exactly
the same arctangent primitive, now at the actual values (f,g).
The first zero and Wronskian give the endpoint sign. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set MeasureTheory
open scoped Interval

def scalarJacobiQuadratic (f g : ℝ → ℝ) (a d t : ℝ) : ℝ :=
  (f t+a*g t)^2+(d*g t)^2

def scalarJacobiReciprocalPrimitive (f g : ℝ → ℝ) (a d t : ℝ) : ℝ :=
  -Real.arctan ((f t+a*g t)/(d*g t))/d

theorem scalarJacobiQuadraticPositive (f g fp gp : ℝ → ℝ) (a d t : ℝ)
    (hd : 0<d) (hW : f t*gp t-fp t*g t=1) :
    0<scalarJacobiQuadratic f g a d t := by
  unfold scalarJacobiQuadratic
  by_contra! h
  have h0 : d*g t=0 := by nlinarith [sq_nonneg (f t+a*g t)]
  have hg : g t=0 := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hd)
  rw [hg] at h hW
  simp at h hW
  have hf : f t=0 := by nlinarith
  rw [hf,zero_mul] at hW
  norm_num at hW

theorem scalarJacobiReciprocalDerivative (f g fp gp : ℝ → ℝ) (a d t : ℝ)
    (hd : 0<d) (hgt : 0<g t)
    (hf : HasDerivAt f (fp t) t) (hg : HasDerivAt g (gp t) t)
    (hW : f t*gp t-fp t*g t=1) :
    HasDerivAt (scalarJacobiReciprocalPrimitive f g a d)
      (1/scalarJacobiQuadratic f g a d t) t := by
  have hden : d*g t≠0 := ne_of_gt (mul_pos hd hgt)
  have hd1 : HasDerivAt (fun s => (f s+a*g s)/(d*g s))
      (-d/(d*g t)^2) t := by
    have h := (hf.add (hg.const_mul a)).div (hg.const_mul d) hden
    convert h using 1
    field_simp [hden]
    simp only [Pi.add_apply]; nlinarith
  have h := ((Real.hasDerivAt_arctan _).comp t hd1).neg.div_const d
  convert h using 1
  unfold scalarJacobiQuadratic
  field_simp [ne_of_gt hd,hden,ne_of_gt hgt,
    ne_of_gt (scalarJacobiQuadraticPositive f g fp gp a d t hd hW)]
  ring

theorem scalarJacobiReciprocalLimit (f g : ℝ → ℝ) (a d T : ℝ)
    (hd : 0<d) (hT : 0<T) (hf : Continuous f) (hg : Continuous g)
    (hf0 : 0<f 0) (hg0 : g 0=0) (hfT : f T<0) (hgT : g T=0)
    (hgpos : ∀ t, 0<t → t<T → 0<g t) :
    Tendsto (scalarJacobiReciprocalPrimitive f g a d) (𝓝[>] (0:ℝ)) (𝓝 (-Real.pi/(2*d))) ∧
    Tendsto (scalarJacobiReciprocalPrimitive f g a d) (𝓝[<] T) (𝓝 (Real.pi/(2*d))) := by
  let X := fun t => f t+a*g t
  let Y := fun t => d*g t
  have hX : Continuous X := hf.add ((continuous_const (y := a)).mul hg)
  have hY : Continuous Y := (continuous_const (y := d)).mul hg
  have hx0 : 0<X 0 := by simpa [X,hg0] using hf0
  have hy0 : Y 0=0 := by simp [Y,hg0]
  have hxT : X T<0 := by simpa [X,hgT] using hfT
  have hyT : Y T=0 := by simp [Y,hgT]
  constructor
  · have hc : Tendsto (fun t => Y t/X t) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
      simpa [Pi.div_def,hy0] using ((hY.continuousAt.div hX.continuousAt (ne_of_gt hx0)).continuousWithinAt (s:=Ioi (0:ℝ))).tendsto
    have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<X t :=
      hX.continuousAt.continuousWithinAt.eventually (lt_mem_nhds hx0)
    have he : scalarJacobiReciprocalPrimitive f g a d =ᶠ[𝓝[>] (0:ℝ)]
        (fun t => -(Real.pi/2-Real.arctan (Y t/X t))/d) := by
      filter_upwards [hpos,Ioo_mem_nhdsGT hT] with t ht hti
      have hy := mul_pos hd (hgpos t hti.1 hti.2)
      have h := Real.arctan_inv_of_pos (div_pos hy ht)
      rw [inv_div] at h
      change -Real.arctan (X t/Y t)/d=_
      rw [h]
    have hA := Real.continuous_arctan.continuousAt.tendsto.comp hc
    have hl := ((tendsto_const_nhds (x := Real.pi/2)).sub hA).neg.div_const d
    have h := hl.congr' he.symm
    simpa [Real.arctan_zero,←neg_div,div_div] using h
  · have hc : Tendsto (fun t => Y t/X t) (𝓝[<] T) (𝓝 (0:ℝ)) := by
      simpa [Pi.div_def,hyT] using ((hY.continuousAt.div hX.continuousAt (ne_of_lt hxT)).continuousWithinAt (s:=Iio T)).tendsto
    have hneg : ∀ᶠ t in 𝓝[<] T, X t<0 :=
      hX.continuousAt.continuousWithinAt.eventually (gt_mem_nhds hxT)
    have he : scalarJacobiReciprocalPrimitive f g a d =ᶠ[𝓝[<] T]
        (fun t => -(-(Real.pi/2)-Real.arctan (Y t/X t))/d) := by
      filter_upwards [hneg,Ioo_mem_nhdsLT hT] with t ht hti
      have hy := mul_pos hd (hgpos t hti.1 hti.2)
      have h := Real.arctan_inv_of_neg (div_neg_of_pos_of_neg hy ht)
      rw [inv_div] at h
      change -Real.arctan (X t/Y t)/d=_
      rw [h]
    have hA := Real.continuous_arctan.continuousAt.tendsto.comp hc
    have hl := ((tendsto_const_nhds (x := -(Real.pi/2))).sub hA).neg.div_const d
    have h := hl.congr' he.symm
    simpa [Real.arctan_zero,div_div] using h

theorem scalarJacobiReciprocalIntegralExact (f g fp gp : ℝ → ℝ)
    (a d T : ℝ) (hd : 0<d) (hT : 0<T)
    (hf : ∀ t, HasDerivAt f (fp t) t) (hg : ∀ t, HasDerivAt g (gp t) t)
    (hf0 : 0<f 0) (hg0 : g 0=0) (hgT : g T=0) (hgpT : gp T<0)
    (hgpos : ∀ t, 0<t → t<T → 0<g t)
    (hW : ∀ t, f t*gp t-fp t*g t=1) :
    ∫ t in (0:ℝ)..T, 1/scalarJacobiQuadratic f g a d t=Real.pi/d := by
  have hfT : f T<0 := by
    have h := hW T
    rw [hgT,mul_zero,sub_zero] at h
    by_contra! hnon
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hnon hgpT.le]
  have hfC : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)
  have hgC : Continuous g := continuous_iff_continuousAt.mpr (fun t => (hg t).continuousAt)
  have hqC : Continuous (scalarJacobiQuadratic f g a d) := by
    unfold scalarJacobiQuadratic
    exact ((hfC.add ((continuous_const (y := a)).mul hgC)).pow 2).add (((continuous_const (y := d)).mul hgC).pow 2)
  have hqi : Continuous (fun t => 1/scalarJacobiQuadratic f g a d t) :=
    continuous_const.div hqC (fun t => ne_of_gt (scalarJacobiQuadraticPositive f g fp gp a d t hd (hW t)))
  obtain ⟨hl,hr⟩ := scalarJacobiReciprocalLimit f g a d T hd hT hfC hgC hf0 hg0 hfT hgT hgpos
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hT
    (fun t ht => scalarJacobiReciprocalDerivative f g fp gp a d t hd
      (hgpos t ht.1 ht.2) (hf t) (hg t) (hW t)) (hqi.intervalIntegrable 0 T) hl hr
  rw [hi]
  field_simp [ne_of_gt hd]
  ring

end
end HomogeneousRanders
