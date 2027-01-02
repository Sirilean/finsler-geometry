import HomogeneousRanders.ActualQuaternionExponential

/-! Explicit global solution of the phase equation when the
radial derivative coefficient is constant. This is exactly
the situation furnished by the mixed support radiality theorem. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem qExpImaginaryInverse (ξ : Q4) (hξ : Q4.Imaginary ξ) (t : ℝ) :
    Q4.mul (Q4.conj (qExpImaginary ξ t)) (qExpImaginary ξ t)=Q4.one ∧
    Q4.mul (qExpImaginary ξ t) (Q4.conj (qExpImaginary ξ t))=Q4.one := by
  rw [Q4.conjMulSelf,Q4.mulConj,qExpImaginaryNorm ξ hξ]
  constructor <;> (apply Q4.extCoordinates <;> simp [Q4.scale,Q4.one])

theorem actualRadialQuaternionPhase (V : ℝ → Q4) (ω : Q4) (a : ℝ)
    (hω : Q4.Imaginary ω) (hV : ∀ t, Q4.Imaginary (V t))
    (hd : ∀ t, HasQDerivAt V (Q4.sub
      (Q4.mul (V t) (Q4.add ω (Q4.scale a (V t))))
      (Q4.mul (Q4.add ω (Q4.scale a (V t))) (V t))) t) :
    ∃ q : ℝ → Q4, q 0=Q4.one ∧ (∀ t, Q4.sqNorm (q t)=1) ∧
      ∀ t, HasQDerivAt q (Q4.mul (q t) (Q4.add ω (Q4.scale a (V t)))) t := by
  let W := qExpImaginary ω
  let b := Q4.scale a (V 0)
  let U := qExpImaginary b
  have hb : Q4.Imaginary b := by change a*(V 0).r=0; rw [hV 0,mul_zero]
  have hVD : ∀ t, HasQDerivAt V (Q4.sub (Q4.mul (V t) ω) (Q4.mul ω (V t))) t := by
    intro t
    have he : Q4.sub (Q4.mul (V t) (Q4.add ω (Q4.scale a (V t))))
        (Q4.mul (Q4.add ω (Q4.scale a (V t))) (V t))=
        Q4.sub (Q4.mul (V t) ω) (Q4.mul ω (V t)) := by
      apply Q4.extCoordinates <;> simp [Q4.add,Q4.sub,Q4.neg,Q4.mul,Q4.scale] <;> ring
    simpa only [he] using hd t
  let C := fun t => Q4.mul (Q4.mul (W t) (V t)) (Q4.conj (W t))
  have hCd : ∀ t, HasQDerivAt C Q4.zero t := by
    intro t
    have hWd := qExpImaginaryDerivative ω hω t
    have hWd' := qConjugatePhaseDerivative W (fun _ => ω) t hω hWd
    have h1 := qDerivativeMul W V _ _ t hWd (hVD t)
    have h2 := qDerivativeMul (fun r => Q4.mul (W r) (V r)) (fun r => Q4.conj (W r)) _ _ t h1 hWd'
    have he : Q4.add
        (Q4.mul (Q4.add (Q4.mul (Q4.mul (W t) ω) (V t))
          (Q4.mul (W t) (Q4.sub (Q4.mul (V t) ω) (Q4.mul ω (V t)))))
          (Q4.conj (W t)))
        (Q4.mul (Q4.mul (W t) (V t)) (Q4.neg (Q4.mul ω (Q4.conj (W t)))))=Q4.zero := by
      apply Q4.extCoordinates <;> simp [Q4.mul,Q4.add,Q4.sub,Q4.neg,Q4.conj,Q4.zero] <;> ring
    rwa [he] at h2
  have hC0 : C 0=V 0 := by
    unfold C W
    rw [qExpImaginaryZero,Q4.oneMul]
    simp [Q4.conj,Q4.one,Q4.mul]
  have he : ∀ t, Q4.mul (V 0) (W t)=Q4.mul (W t) (V t) := by
    intro t
    have h := congrArg (fun p => Q4.mul p (W t)) ((qDerivativeZeroGlobal C hCd t).trans hC0)
    change Q4.mul (Q4.mul (Q4.mul (W t) (V t)) (Q4.conj (W t))) (W t)=
      Q4.mul (V 0) (W t) at h
    rw [Q4.mulAssoc,(qExpImaginaryInverse ω hω t).1,Q4.mulOne] at h
    exact h.symm
  let q := fun t => Q4.mul (U t) (W t)
  refine ⟨q,?_,?_,?_⟩
  · unfold q U W
    rw [qExpImaginaryZero,qExpImaginaryZero,Q4.oneMul]
  · intro t
    unfold q U W
    rw [Q4.sqNormMul,qExpImaginaryNorm b hb,qExpImaginaryNorm ω hω,mul_one]
  · intro t
    have h := qDerivativeMul U W _ _ t (qExpImaginaryDerivative b hb t)
      (qExpImaginaryDerivative ω hω t)
    have hmove : Q4.mul b (W t)=Q4.mul (W t) (Q4.scale a (V t)) := by
      change Q4.mul (Q4.scale a (V 0)) (W t)=_
      have h' := congrArg (Q4.scale a) (he t)
      calc
        _=Q4.scale a (Q4.mul (V 0) (W t)) := by
          apply Q4.extCoordinates <;> simp [Q4.mul,Q4.scale] <;> ring
        _=Q4.scale a (Q4.mul (W t) (V t)) := h'
        _=_ := by apply Q4.extCoordinates <;> simp [Q4.mul,Q4.scale] <;> ring
    have heq : Q4.add (Q4.mul (Q4.mul (U t) b) (W t))
        (Q4.mul (U t) (Q4.mul (W t) ω))=
        Q4.mul (q t) (Q4.add ω (Q4.scale a (V t))) := by
      rw [Q4.mulAssoc,hmove,←Q4.mulAssoc,←Q4.mulAssoc]
      apply Q4.extCoordinates <;> simp [q,Q4.mul,Q4.add,Q4.scale] <;> ring
    rwa [heq] at h

end
end HomogeneousRanders
