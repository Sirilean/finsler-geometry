import HomogeneousRanders.ReciprocalAreaIntegral

/-! The paper's reciprocal-area estimate for the literal
2×2 matrix pencil. Positivity on the half circle yields a
positive completed-square determinant; the arctangent integral
and squared-difference estimate give the exact Wronskian bound. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped Interval

def areaPencilDet (a b c d t : ℝ) : ℝ :=
  (Real.cos t+Real.sin t*a)*(Real.cos t+Real.sin t*d)-
    (Real.sin t*b)*(Real.sin t*c)

theorem areaPencilSquarePositive (a b c d : ℝ)
    (hpos : ∀ t, 0≤t → t≤Real.pi → 0<areaPencilDet a b c d t) :
    0<(a*d-b*c)-(a+d)^2/4 := by
  let m := (a+d)/2
  let φ := Real.arctan m
  let t := Real.pi/2+φ
  have hφ := Real.arctan_mem_Ioo m
  have ht : 0<t := by unfold t φ; linarith [hφ.1]
  have ht' : t<Real.pi := by unfold t φ; linarith [hφ.2]
  have hcos : 0<Real.cos φ := Real.cos_pos_of_mem_Ioo hφ
  have htcos : Real.cos t= -Real.sin φ := by
    unfold t
    simp [Real.cos_add]
  have htsin : Real.sin t=Real.cos φ := by
    unfold t
    simp [Real.sin_add]
  have htan : Real.sin φ=m*Real.cos φ := by
    have h := Real.tan_arctan m
    change Real.tan φ=m at h
    rw [Real.tan_eq_sin_div_cos] at h
    exact (div_eq_iff (ne_of_gt hcos)).mp h
  have h := hpos t ht.le ht'.le
  unfold areaPencilDet at h
  rw [htcos,htsin,htan] at h
  have he : (- (m*Real.cos φ)+Real.cos φ*a)*
      (- (m*Real.cos φ)+Real.cos φ*d)-
      (Real.cos φ*b)*(Real.cos φ*c)=
      (Real.cos φ)^2*((a*d-b*c)-(a+d)^2/4) := by
    unfold m
    ring
  rw [he] at h
  exact (mul_pos_iff_of_pos_left (pow_pos hcos 2)).mp h

theorem areaPencilReciprocalIntegral (a b c d : ℝ)
    (hpos : ∀ t, 0≤t → t≤Real.pi → 0<areaPencilDet a b c d t) :
    ∫ t in (0:ℝ)..Real.pi, 1/areaPencilDet a b c d t=
      Real.pi/Real.sqrt ((a*d-b*c)-(a+d)^2/4) := by
  let m := (a+d)/2
  let δ := Real.sqrt ((a*d-b*c)-(a+d)^2/4)
  have hδs := areaPencilSquarePositive a b c d hpos
  have hδ : 0<δ := Real.sqrt_pos.mpr hδs
  have hδ2 : δ^2=(a*d-b*c)-(a+d)^2/4 := Real.sq_sqrt hδs.le
  have heq : areaPencilDet a b c d=reciprocalAreaQ m δ := by
    funext t
    unfold areaPencilDet reciprocalAreaQ m
    rw [mul_pow, hδ2]
    ring
  rw [heq]
  exact reciprocalAreaIntegralExact m δ hδ

theorem areaPencilIntegralLowerEstimate (a b c d P : ℝ) (hP : 0<P)
    (hpos : ∀ t, 0≤t → t≤Real.pi → 0<areaPencilDet a b c d t) :
    (1/Real.pi)*(∫ t in (0:ℝ)..Real.pi, 1/(P*areaPencilDet a b c d t))≥
      2/|P*(c-b)| := by
  let δ := Real.sqrt ((a*d-b*c)-(a+d)^2/4)
  have hδs := areaPencilSquarePositive a b c d hpos
  have hδ : 0<δ := Real.sqrt_pos.mpr hδs
  have hδ2 : δ^2=(a*d-b*c)-(a+d)^2/4 := Real.sq_sqrt hδs.le
  have hsk : c-b≠0 := skewNonzeroOfPosDet a b c d (by linarith)
  have habs : 0< |c-b| := abs_pos.mpr hsk
  have hbnd : 2*δ≤ |c-b| := by
    by_contra! h
    have hprod : 0<(2*δ- |c-b|)*(2*δ+ |c-b|) :=
      mul_pos (sub_pos.mpr h) (by positivity)
    have habs2 : |c-b|^2=(c-b)^2 := sq_abs _
    nlinarith [areaDetBound a b c d]
  have heq : (fun t => 1/(P*areaPencilDet a b c d t))=
      (fun t => P⁻¹*(1/areaPencilDet a b c d t)) := by
    funext t
    simp [one_div,mul_inv_rev,mul_comm]
  rw [heq,intervalIntegral.integral_const_mul,areaPencilReciprocalIntegral a b c d hpos]
  change 2/|P*(c-b)|≤(1/Real.pi)*(P⁻¹*(Real.pi/δ))
  rw [abs_mul,abs_of_pos hP]
  have h1 : (1/Real.pi)*(P⁻¹*(Real.pi/δ))=1/(P*δ) := by
    field_simp [ne_of_gt Real.pi_pos,ne_of_gt hP,ne_of_gt hδ]
  rw [h1]
  apply (div_le_div_iff₀ (mul_pos hP habs) (mul_pos hP hδ)).mpr
  nlinarith [mul_nonneg hP.le (sub_nonneg.mpr hbnd)]

end
end HomogeneousRanders
