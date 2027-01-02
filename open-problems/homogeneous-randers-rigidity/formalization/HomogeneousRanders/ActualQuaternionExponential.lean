import HomogeneousRanders.RadialProfileCoefficients

/-! Explicit imaginary quaternion exponentials and their exact
derivative, unit norm and generator commutation. These will
produce the nonautonomous right phase without an ODE postulate. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

open scoped Classical in
def qExpImaginary (ξ : Q4) (t : ℝ) : Q4 :=
  if ξ=Q4.zero then Q4.one else
    qUnitPhase (Q4.scale (Real.sqrt (Q4.sqNorm ξ))⁻¹ ξ)
      (Real.sqrt (Q4.sqNorm ξ)*t)

theorem qUnitPhaseDerivativeScaled (u : Q4) (hu : Q4.Imaginary u)
    (hu1 : Q4.sqNorm u=1) (a t : ℝ) :
    HasQDerivAt (fun r => qUnitPhase u (a*r))
      (Q4.mul (qUnitPhase u (a*t)) (Q4.scale a u)) t := by
  have hline : HasDerivAt (fun r : ℝ => a*r) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  have hcos := hline.cos
  have hsin := hline.sin
  have hur : u.r=0 := hu
  have hsq : u.i*u.i+u.j*u.j+u.k*u.k=1 := by
    simpa [Q4.sqNorm,Q4.ip,hur] using hu1
  refine ⟨?_,?_,?_,?_⟩
  · convert hcos using 1 <;> simp [qUnitPhase,Q4.add,Q4.realQ,Q4.scale,Q4.mul,Q4.one,hur]
    nlinarith [congrArg (fun z => (-a*Real.sin (a*t))*z) hsq]
  · convert hsin.mul_const u.i using 1 <;>
      simp [qUnitPhase,Q4.add,Q4.realQ,Q4.scale,Q4.mul,Q4.one,hur]; ring
  · convert hsin.mul_const u.j using 1 <;>
      simp [qUnitPhase,Q4.add,Q4.realQ,Q4.scale,Q4.mul,Q4.one,hur]; ring
  · convert hsin.mul_const u.k using 1 <;>
      simp [qUnitPhase,Q4.add,Q4.realQ,Q4.scale,Q4.mul,Q4.one,hur]; ring

theorem qExpImaginaryZero (ξ : Q4) : qExpImaginary ξ 0=Q4.one := by
  by_cases h : ξ=Q4.zero
  · simp [qExpImaginary,h]
  · simp [qExpImaginary,h,qUnitPhaseZero]

theorem qExpImaginaryNorm (ξ : Q4) (hξ : Q4.Imaginary ξ) (t : ℝ) :
    Q4.sqNorm (qExpImaginary ξ t)=1 := by
  by_cases h : ξ=Q4.zero
  · simp [qExpImaginary,h,Q4.sqNorm,Q4.ip,Q4.one]
  · let r := Real.sqrt (Q4.sqNorm ξ)
    have hr : 0<r := Real.sqrt_pos.mpr
      (lt_of_le_of_ne (Q4.sqNormNonneg ξ) (fun h' => h (qSquareNormZero ξ h'.symm)))
    have hξr : Q4.Imaginary (Q4.scale r⁻¹ ξ) := by
      change r⁻¹*ξ.r=0
      rw [show ξ.r=0 from hξ,mul_zero]
    have hξ1 : Q4.sqNorm (Q4.scale r⁻¹ ξ)=1 := by
      rw [qScaleNormSquare,←Real.sq_sqrt (Q4.sqNormNonneg ξ)]
      field_simp [ne_of_gt hr]
      rfl
    simpa [qExpImaginary,h,r] using qUnitPhaseNorm _ hξr hξ1 (r*t)

theorem qExpImaginaryDerivative (ξ : Q4) (hξ : Q4.Imaginary ξ) (t : ℝ) :
    HasQDerivAt (qExpImaginary ξ) (Q4.mul (qExpImaginary ξ t) ξ) t := by
  by_cases h : ξ=Q4.zero
  · subst ξ
    unfold qExpImaginary
    simp only [if_true,Q4.mulZero]
    exact ⟨hasDerivAt_const t (1:ℝ),hasDerivAt_const t (0:ℝ),hasDerivAt_const t (0:ℝ),hasDerivAt_const t (0:ℝ)⟩
  · let r := Real.sqrt (Q4.sqNorm ξ)
    have hr : 0<r := Real.sqrt_pos.mpr
      (lt_of_le_of_ne (Q4.sqNormNonneg ξ) (fun h' => h (qSquareNormZero ξ h'.symm)))
    let u := Q4.scale r⁻¹ ξ
    have hu : Q4.Imaginary u := by change r⁻¹*ξ.r=0; rw [show ξ.r=0 from hξ,mul_zero]
    have hu1 : Q4.sqNorm u=1 := by
      unfold u
      rw [qScaleNormSquare,←Real.sq_sqrt (Q4.sqNormNonneg ξ)]
      field_simp [ne_of_gt hr]
      rfl
    have he : Q4.scale r u=ξ := by
      unfold u
      apply Q4.extCoordinates <;> simp [Q4.scale] <;> field_simp [ne_of_gt hr]
    have hd := qUnitPhaseDerivativeScaled u hu hu1 r t
    rw [he] at hd
    unfold qExpImaginary
    simpa [h,r,u] using hd

theorem qExpImaginaryCommutes (ξ : Q4) (t : ℝ) :
    Q4.mul (qExpImaginary ξ t) ξ=Q4.mul ξ (qExpImaginary ξ t) := by
  by_cases h : ξ=Q4.zero
  · simp [h,Q4.mulZero,Q4.zeroMul]
  · apply Q4.extCoordinates <;>
      simp [qExpImaginary,h,qUnitPhase,Q4.realQ,Q4.add,Q4.scale,Q4.mul,Q4.one] <;> ring

theorem qDerivativeConstantRealScale (q : ℝ → Q4) (a : Q4) (c t : ℝ)
    (h : HasQDerivAt q a t) :
    HasQDerivAt (fun r => Q4.scale c (q r)) (Q4.scale c a) t :=
  ⟨h.1.const_mul c,h.2.1.const_mul c,h.2.2.1.const_mul c,h.2.2.2.const_mul c⟩

theorem qDerivativeZeroGlobal (q : ℝ → Q4)
    (h : ∀ t, HasQDerivAt q Q4.zero t) : ∀ t, q t=q 0 := by
  intro t
  apply Q4.extCoordinates
  · exact zeroDerivativeGlobal _ (fun r => (h r).1) t 0
  · exact zeroDerivativeGlobal _ (fun r => (h r).2.1) t 0
  · exact zeroDerivativeGlobal _ (fun r => (h r).2.2.1) t 0
  · exact zeroDerivativeGlobal _ (fun r => (h r).2.2.2) t 0

end
end HomogeneousRanders
