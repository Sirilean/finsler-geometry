import HomogeneousRanders.SU2CylinderHamiltonian

/-! Exact conversion of the genuine body Euler vector into the
paper's longitude-height Hamilton system. The identity holds for
arbitrary ambient covectors, not just tangent gradients. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators

theorem su2CylinderCrossComponents (θ z : ℝ) (g : Vec (Fin 3))
    (hz : -1<z) (hz' : z<1) :
    su2BodyCross (bodyDirection θ z) g=
      (dot g (su2BodyTheta θ z)) • su2BodyHeight θ z-
      (dot g (su2BodyHeight θ z)) • su2BodyTheta θ z := by
  let r := Real.sqrt (1-z^2)
  have hr : 0<r := Real.sqrt_pos.mpr (by nlinarith)
  have htr := Real.sin_sq_add_cos_sq θ
  funext i
  fin_cases i
  · simp [su2BodyCross,imagCoordinates,imag3,Q4.cross,bodyDirection,su2BodyTheta,
      su2BodyHeight,dot,Fin.sum_univ_succ,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (show 0<1-z^2 by nlinarith))]
    nlinarith [congrArg (fun b => z*g 1*b) htr]
  · simp [su2BodyCross,imagCoordinates,imag3,Q4.cross,bodyDirection,su2BodyTheta,
      su2BodyHeight,dot,Fin.sum_univ_succ,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (show 0<1-z^2 by nlinarith))]
    nlinarith [congrArg (fun b => z*g 0*b) htr]
  · simp [su2BodyCross,imagCoordinates,imag3,Q4.cross,bodyDirection,su2BodyTheta,
      su2BodyHeight,dot,Fin.sum_univ_succ,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring

theorem su2CylinderActualHamiltonVector (F : SphereMetric (QIndex 1))
    (θ z : ℝ) (hz : -1<z) (hz' : z<1) :
    (2:ℝ) • su2BodyCross (bodyDirection θ z)
      (su2BodySphericalGrad F (bodyDirection θ z))=
    (-2*su2CylinderDHeight F θ z) • su2BodyTheta θ z+
      (2*su2CylinderDTheta F θ z) • su2BodyHeight θ z := by
  rw [su2CylinderCrossComponents θ z _ hz hz']
  obtain ⟨ht,hh⟩ := su2CylinderPartialReadouts F θ z hz hz'
  rw [←ht,←hh]
  funext i
  simp [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
  ring

theorem su2CylinderCoordinatesUnique (θ z : ℝ) (hz : -1<z) (hz' : z<1)
    (a b c d : ℝ)
    (h : a • su2BodyTheta θ z+b • su2BodyHeight θ z=
       c • su2BodyTheta θ z+d • su2BodyHeight θ z) : a=c ∧ b=d := by
  let r := Real.sqrt (1-z^2)
  have hr : 0<r := Real.sqrt_pos.mpr (by nlinarith)
  obtain ⟨_,_,huv,huu,hvv,_,_⟩ := su2BodyCylinderBasis θ z hz hz'
  have h1 := congrArg (fun w => dot w (su2BodyTheta θ z)) h
  have h2 := congrArg (fun w => dot w (su2BodyHeight θ z)) h
  have hvu : dot (su2BodyHeight θ z) (su2BodyTheta θ z)=0 := by
    rw [dotSwapActual,huv]
  simp only [dotAddLeft,dotSmulLeft,huu,hvv,huv,hvu,mul_zero,zero_add,add_zero] at h1 h2
  exact ⟨mul_right_cancel₀ (pow_ne_zero 2 (ne_of_gt hr)) h1,
         mul_right_cancel₀ (inv_ne_zero (pow_ne_zero 2 (ne_of_gt hr))) h2⟩

end
end HomogeneousRanders
