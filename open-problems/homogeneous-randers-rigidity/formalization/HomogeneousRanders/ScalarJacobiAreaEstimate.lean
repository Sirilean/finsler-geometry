import HomogeneousRanders.ScalarJacobiReciprocalIntegral

/-! The variable scalar Jacobi pencil has positive determinant
along the actual interval. An intermediate-value argument
replaces the half-circle argument, and the exact primitive
gives the same lower bound without a chosen global phase. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set
open scoped Interval

def scalarAreaPencilDet (f g : ℝ → ℝ) (a b c d t : ℝ) : ℝ :=
  (f t+g t*a)*(f t+g t*d)-(g t*b)*(g t*c)

theorem scalarAreaPencilSquarePositive (f g fp gp : ℝ → ℝ) (a b c d T : ℝ)
    (hT : 0<T) (hf : ∀ t, HasDerivAt f (fp t) t) (hg : ∀ t, HasDerivAt g (gp t) t)
    (hf0 : 0<f 0) (hg0 : g 0=0) (hgT : g T=0) (hgpT : gp T<0)
    (hgpos : ∀ t, 0<t → t<T → 0<g t)
    (hW : ∀ t, f t*gp t-fp t*g t=1)
    (hpos : ∀ t∈Icc (0:ℝ) T, 0<scalarAreaPencilDet f g a b c d t) :
    0<(a*d-b*c)-(a+d)^2/4 := by
  let m := (a+d)/2
  let φ := fun t => f t+m*g t
  have hfT : f T<0 := by
    have h := hW T
    rw [hgT,mul_zero,sub_zero] at h
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hn hgpT.le]
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)
  have hgc : Continuous g := continuous_iff_continuousAt.mpr (fun t => (hg t).continuousAt)
  have hc : Continuous φ := hfc.add ((continuous_const (y := m)).mul hgc)
  have hφ0 : 0<φ 0 := by simpa [φ,hg0] using hf0
  have hφT : φ T<0 := by simpa [φ,hgT] using hfT
  have him : (0:ℝ)∈φ '' Icc (0:ℝ) T :=
    intermediate_value_Icc' hT.le hc.continuousOn ⟨hφT.le,hφ0.le⟩
  obtain ⟨t,ht,hφt⟩ := him
  have ht0 : 0<t := by
    apply lt_of_le_of_ne ht.1
    intro he
    rw [←he] at hφt
    linarith
  have htT : t<T := by
    apply lt_of_le_of_ne ht.2
    intro he
    rw [he] at hφt
    linarith
  have hg' := hgpos t ht0 htT
  have h := hpos t ht
  have hft : f t= -m*g t := by unfold φ at hφt; linarith
  rw [scalarAreaPencilDet,hft] at h
  have he : (-m*g t+g t*a)*(-m*g t+g t*d)-(g t*b)*(g t*c)=
      (g t)^2*((a*d-b*c)-(a+d)^2/4) := by unfold m;ring
  rw [he] at h
  exact (mul_pos_iff_of_pos_left (pow_pos hg' 2)).mp h

theorem scalarAreaPencilIntegralExact (f g fp gp : ℝ → ℝ) (a b c d T : ℝ)
    (hT : 0<T) (hf : ∀ t, HasDerivAt f (fp t) t) (hg : ∀ t, HasDerivAt g (gp t) t)
    (hf0 : 0<f 0) (hg0 : g 0=0) (hgT : g T=0) (hgpT : gp T<0)
    (hgpos : ∀ t, 0<t → t<T → 0<g t)
    (hW : ∀ t, f t*gp t-fp t*g t=1)
    (hpos : ∀ t∈Icc (0:ℝ) T, 0<scalarAreaPencilDet f g a b c d t) :
    ∫ t in (0:ℝ)..T, 1/scalarAreaPencilDet f g a b c d t=
      Real.pi/Real.sqrt ((a*d-b*c)-(a+d)^2/4) := by
  let m := (a+d)/2
  let δ := Real.sqrt ((a*d-b*c)-(a+d)^2/4)
  have hδ2 := scalarAreaPencilSquarePositive f g fp gp a b c d T hT hf hg
    hf0 hg0 hgT hgpT hgpos hW hpos
  have hδ : 0<δ := Real.sqrt_pos.mpr hδ2
  have hd2 : δ^2=(a*d-b*c)-(a+d)^2/4 := Real.sq_sqrt hδ2.le
  have he : scalarAreaPencilDet f g a b c d=scalarJacobiQuadratic f g m δ := by
    funext t
    unfold scalarAreaPencilDet scalarJacobiQuadratic m
    rw [mul_pow,hd2]
    ring
  rw [he]
  exact scalarJacobiReciprocalIntegralExact f g fp gp m δ T hδ hT hf hg
    hf0 hg0 hgT hgpT hgpos hW

theorem scalarAreaPencilIntegralLowerEstimate (f g fp gp : ℝ → ℝ) (a b c d P : ℝ)
    (hP : 0<P) (hf : ∀ t, HasDerivAt f (fp t) t) (hg : ∀ t, HasDerivAt g (gp t) t)
    (hf0 : 0<f 0) (hg0 : g 0=0) (hgT : g Real.pi=0) (hgpT : gp Real.pi<0)
    (hgpos : ∀ t, 0<t → t<Real.pi → 0<g t)
    (hW : ∀ t, f t*gp t-fp t*g t=1)
    (hpos : ∀ t∈Icc (0:ℝ) Real.pi, 0<scalarAreaPencilDet f g a b c d t) :
    (1/Real.pi)*(∫ t in (0:ℝ)..Real.pi, 1/(P*scalarAreaPencilDet f g a b c d t))≥
      2/|P*(c-b)| := by
  let δ := Real.sqrt ((a*d-b*c)-(a+d)^2/4)
  have hδs := scalarAreaPencilSquarePositive f g fp gp a b c d Real.pi Real.pi_pos
    hf hg hf0 hg0 hgT hgpT hgpos hW hpos
  have hδ : 0<δ := Real.sqrt_pos.mpr hδs
  have hδ2 : δ^2=(a*d-b*c)-(a+d)^2/4 := Real.sq_sqrt hδs.le
  have hsk : c-b≠0 := skewNonzeroOfPosDet a b c d (by linarith)
  have habs : 0 < |c-b| := abs_pos.mpr hsk
  have hbnd : 2*δ≤|c-b| := by
    by_contra! h
    have hprod : 0<(2*δ-|c-b|)*(2*δ+|c-b|) :=
      mul_pos (sub_pos.mpr h) (by positivity)
    have habs2 : |c-b|^2=(c-b)^2 := sq_abs _
    nlinarith [areaDetBound a b c d]
  have heq : (fun t => 1/(P*scalarAreaPencilDet f g a b c d t))=
      (fun t => P⁻¹*(1/scalarAreaPencilDet f g a b c d t)) := by
    funext t
    simp [one_div,mul_inv_rev,mul_comm]
  rw [heq,intervalIntegral.integral_const_mul,
    scalarAreaPencilIntegralExact f g fp gp a b c d Real.pi Real.pi_pos hf hg
      hf0 hg0 hgT hgpT hgpos hW hpos]
  change 2/|P*(c-b)|≤(1/Real.pi)*(P⁻¹*(Real.pi/δ))
  rw [abs_mul,abs_of_pos hP]
  have h1 : (1/Real.pi)*(P⁻¹*(Real.pi/δ))=1/(P*δ) := by
    field_simp [ne_of_gt Real.pi_pos,ne_of_gt hP,ne_of_gt hδ]
  rw [h1]
  apply (div_le_div_iff₀ (mul_pos hP habs) (mul_pos hP hδ)).mpr
  nlinarith [mul_nonneg hP.le (sub_nonneg.mpr hbnd)]

end
end HomogeneousRanders
