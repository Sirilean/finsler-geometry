import HomogeneousRanders.ActualSU2Euler

/-! An oriented orthonormal pair on the actual body two-plane
spans it. Use literal cross-product identities, so the inverse
Gram calculation needs neither a matrix certificate nor an
unsupplied rank assertion. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators

theorem su2BodyCrossTripleLeft (u v w : Vec (Fin 3)) :
    su2BodyCross (su2BodyCross u v) w=(dot u w) • v-(dot v w) • u := by
  funext i
  fin_cases i <;>
    simp [su2BodyCross,imagCoordinates,imag3,Q4.cross,dot,Fin.sum_univ_succ,
      Pi.smul_apply,Pi.sub_apply,smul_eq_mul] <;> ring

theorem su2BodyCrossTripleRight (u v w : Vec (Fin 3)) :
    su2BodyCross u (su2BodyCross v w)=(dot u w) • v-(dot u v) • w := by
  funext i
  fin_cases i <;>
    simp [su2BodyCross,imagCoordinates,imag3,Q4.cross,dot,Fin.sum_univ_succ,
      Pi.smul_apply,Pi.sub_apply,smul_eq_mul] <;> ring

theorem su2BodyCrossSubSmul (u v w : Vec (Fin 3)) (a b : ℝ) :
    su2BodyCross u (a • v-b • w)=a • su2BodyCross u v-b • su2BodyCross u w := by
  funext i
  fin_cases i <;>
    simp [su2BodyCross,imagCoordinates,imag3,Q4.cross,Pi.smul_apply,Pi.sub_apply,
      smul_eq_mul] <;> ring

theorem su2OrientedPlaneSpan (n e f u : Vec (Fin 3))
    (hn : dot n n=1) (he : dot e e=1) (hf : dot f f=1)
    (hef : dot e f=0) (hor : su2BodyCross e f=n) (hu : dot n u=0) :
    u=(dot e u) • e+(dot f u) • f := by
  have hfe : dot f e=0 := by rw [dotSwapActual,hef]
  have hne : su2BodyCross n e=f := by
    rw [←hor,su2BodyCrossTripleLeft,he,hfe,one_smul,zero_smul,sub_zero]
  have hnf : su2BodyCross n f= -e := by
    rw [←hor,su2BodyCrossTripleLeft,hef,hf,zero_smul,one_smul,zero_sub]
  have hnu : su2BodyCross n u=(dot e u) • f-(dot f u) • e := by
    rw [←hor,su2BodyCrossTripleLeft]
  have hnn := su2BodyCrossTripleRight n n u
  rw [hu,hn,zero_smul,one_smul,zero_sub,hnu,su2BodyCrossSubSmul,hnf,hne] at hnn
  have heq := congrArg Neg.neg hnn
  simpa [smul_neg,sub_eq_add_neg,neg_add,neg_neg,add_comm] using heq.symm

end
end HomogeneousRanders
