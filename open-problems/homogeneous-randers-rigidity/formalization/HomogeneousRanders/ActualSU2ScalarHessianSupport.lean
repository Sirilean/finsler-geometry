import HomogeneousRanders.ActualSU2ScalarHessianAffineCylinder

/-! The closed cylinder covers the actual round sphere, including
both poles. The affine expression obtained from the actual
support Hessian equality is thus global in the body direction. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators

theorem actualBodyDirectionSurjective (n : Vec (Fin 3)) (hn : dot n n=1) :
    ∃ θ z : ℝ, -1≤z ∧ z≤1 ∧ bodyDirection θ z=n := by
  let u := n 0
  let v := n 1
  let z := n 2
  have hn' : u^2+v^2+z^2=1 := by
    simp [dot,Fin.sum_univ_succ,u,v,z,pow_two] at hn ⊢
    linarith
  have hz : -1≤z := by nlinarith [sq_nonneg u,sq_nonneg v]
  have hz' : z≤1 := by nlinarith [sq_nonneg u,sq_nonneg v]
  rcases eq_or_lt_of_le hz with h | h
  · have hu : u=0 := by nlinarith [sq_nonneg v]
    have hv : v=0 := by nlinarith [sq_nonneg u]
    refine ⟨0,z,hz,hz',?_⟩
    funext i
    fin_cases i
    · change Real.sqrt (1-z^2)*Real.cos 0=u
      rw [←h,hu]; norm_num
    · change Real.sqrt (1-z^2)*Real.sin 0=v
      rw [hv]; simp
    · rfl
  rcases eq_or_lt_of_le hz' with h'|h'
  · have hu : u=0 := by nlinarith [sq_nonneg v]
    have hv : v=0 := by nlinarith [sq_nonneg u]
    refine ⟨0,z,hz,hz',?_⟩
    funext i
    fin_cases i
    · change Real.sqrt (1-z^2)*Real.cos 0=u
      rw [h',hu]; norm_num
    · change Real.sqrt (1-z^2)*Real.sin 0=v
      rw [hv]; simp
    · rfl
  let r := Real.sqrt (1-z^2)
  have hr : 0<r := Real.sqrt_pos.mpr (by nlinarith)
  have hr2 : r^2=1-z^2 := Real.sq_sqrt (by nlinarith)
  have hunit : (u/r)^2+(v/r)^2=1 := by
    field_simp [ne_of_gt hr]
    nlinarith
  have hu1 : -1≤u/r := by nlinarith [sq_nonneg (v/r)]
  have hu2 : u/r≤1 := by nlinarith [sq_nonneg (v/r)]
  let a := Real.arccos (u/r)
  have hcos : Real.cos a=u/r := Real.cos_arccos hu1 hu2
  have hsin0 : 0≤Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi
    (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have hsin2 : (Real.sin a)^2=(v/r)^2 := by
    nlinarith [Real.sin_sq_add_cos_sq a]
  let θ := if 0≤v then a else -a
  have htcos : Real.cos θ=u/r := by
    unfold θ
    split_ifs <;> simp [hcos,Real.cos_neg]
  have htsin : Real.sin θ=v/r := by
    unfold θ
    split_ifs with hv
    · have hvr : 0≤v/r := div_nonneg hv hr.le
      have hzero : (Real.sin a-v/r)*(Real.sin a+v/r)=0 := by nlinarith
      rcases mul_eq_zero.mp hzero with h0|h0 <;> linarith
    · have hvr : v/r<0 := div_neg_of_neg_of_pos (lt_of_not_ge hv) hr
      rw [Real.sin_neg]
      have hzero : (Real.sin a-v/r)*(Real.sin a+v/r)=0 := by nlinarith
      rcases mul_eq_zero.mp hzero with h0|h0 <;> linarith
  refine ⟨θ,z,hz,hz',?_⟩
  funext i
  fin_cases i
  · change r*Real.cos θ=u
    rw [htcos]; field_simp [ne_of_gt hr]
  · change r*Real.sin θ=v
    rw [htsin]; field_simp [ne_of_gt hr]
  · rfl

theorem actualSU2ScalarHessianGlobalSupport (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F)
    (hB : ∀ n : Vec (Fin 3), dot n n=1 → ∃ c : ℝ,
      ∀ a b, dot n a=0 → dot n b=0 → su2BodyHessian F n a b=c*dot a b) :
    ∃ c : ℝ, ∃ w : Vec (Fin 3), ∀ n, dot n n=1 →
      bodySupport F n=c+dot w n := by
  refine ⟨su2CylinderHessianScalar F 0 0,su2ScalarHessianCenter F,?_⟩
  intro n hn
  obtain ⟨θ,z,hz,hz',he⟩ := actualBodyDirectionSurjective n hn
  rw [←he]
  exact actualSU2ScalarHessianSupportClosedCylinder F hF hB θ z hz hz'

end
end HomogeneousRanders
