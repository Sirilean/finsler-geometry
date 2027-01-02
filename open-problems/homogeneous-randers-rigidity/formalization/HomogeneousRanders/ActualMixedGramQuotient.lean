import HomogeneousRanders.ActualPositiveJetQuotient

/-! Genuine fourth-order Gram correction limit. The horizontal
quaternion b(t) is zero initially with actual derivative μ real.
Scale b by 1/t, take its four ordinary real limits, and use the
continuous actual mixed correction D. Conjugation is quadratic in
b, so the norm Gram correction divided by t⁴ has exact limit
μ⁴〈D(0)ξ,ξ〉. No smoothness of D beyond its proved continuity is
needed for the limit. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped ContDiff BigOperators

def actualQCoordinates (b : Q4) : Vec (Fin 4) := ![b.r,b.i,b.j,b.k]
def actualQFromCoordinates (v : Vec (Fin 4)) : Q4 := ⟨v 0,v 1,v 2,v 3⟩

theorem actualQCoordinateRoundTrip (b : Q4) : actualQFromCoordinates (actualQCoordinates b)=b := by
  cases b;rfl

theorem actualQConjugationCoordinateContinuous (ξ : Q4) :
    Continuous (fun v : Vec (Fin 4)=>imagCoordinates
      (Q4.mul (Q4.mul (Q4.conj (actualQFromCoordinates v)) ξ) (actualQFromCoordinates v))) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [imagCoordinates,actualQFromCoordinates,Q4.mul,Q4.conj] <;> fun_prop

theorem actualQScaleFirstQuotient (b : ℝ→Q4) (μ : ℝ)
    (hb0 : b 0=Q4.zero) (hD : HasQDerivAt b (Q4.realQ μ) 0)
    (hs : ∀ i,ContDiffAt ℝ ∞ (fun t=>actualQCoordinates (b t) i) 0) :
    Tendsto (fun t=>actualQCoordinates (Q4.scale t⁻¹ (b t)))
      (nhdsWithin 0 (Ioi 0)) (nhds (actualQCoordinates (Q4.realQ μ))) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have h0 : (fun t=>actualQCoordinates (b t) i) 0=0 := by dsimp only; rw [hb0];fin_cases i <;> rfl
  have hd : HasDerivAt (fun t=>actualQCoordinates (b t) i) (actualQCoordinates (Q4.realQ μ) i) 0 := by
    fin_cases i
    · exact hD.1
    · exact hD.2.1
    · exact hD.2.2.1
    · exact hD.2.2.2
  have hd' : Tendsto (deriv (fun t=>actualQCoordinates (b t) i))
      (nhdsWithin 0 (Ioi 0)) (nhds (actualQCoordinates (Q4.realQ μ) i)) := by
    have hc : ContDiffAt ℝ ∞ (deriv (fun t=>actualQCoordinates (b t) i)) 0 := ((hs i).fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
    have h := hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [hd.deriv] at h
    exact h
  have h := positiveJetQuotientFromDerivative 1 (by norm_num) _ (hs i) h0 _ (by simpa using hd')
  have he : (fun t=>actualQCoordinates (Q4.scale t⁻¹ (b t)) i)=
      (fun t=>(actualQCoordinates (b t) i)/t) := by
    funext t
    fin_cases i <;> simp [actualQCoordinates,Q4.scale,div_eq_mul_inv,mul_comm]
  rw [he]
  simpa using h

theorem actualQConjugationScaledLimit (b : ℝ→Q4) (μ : ℝ) (ξ : Q4)
    (hb0 : b 0=Q4.zero) (hD : HasQDerivAt b (Q4.realQ μ) 0)
    (hs : ∀ i,ContDiffAt ℝ ∞ (fun t=>actualQCoordinates (b t) i) 0) :
    Tendsto (fun t=>(t^2)⁻¹ • imagCoordinates (Q4.mul (Q4.mul (Q4.conj (b t)) ξ) (b t)))
      (nhdsWithin 0 (Ioi 0)) (nhds (μ^2 • imagCoordinates ξ)) := by
  have h := (actualQConjugationCoordinateContinuous ξ).continuousAt.tendsto.comp
    (actualQScaleFirstQuotient b μ hb0 hD hs)
  have he : (fun t=>imagCoordinates
      (Q4.mul (Q4.mul (Q4.conj (actualQFromCoordinates
        (actualQCoordinates (Q4.scale t⁻¹ (b t))))) ξ)
        (actualQFromCoordinates (actualQCoordinates (Q4.scale t⁻¹ (b t))))))=
      (fun t=>(t^2)⁻¹ • imagCoordinates (Q4.mul (Q4.mul (Q4.conj (b t)) ξ) (b t))) := by
    funext t i
    rw [actualQCoordinateRoundTrip]
    fin_cases i <;> simp [Q4.scale,Q4.mul,Q4.conj,imagCoordinates,Pi.smul_apply,smul_eq_mul,pow_succ, mul_inv_rev] <;> ring
  rw [Function.comp_def,he] at h
  have hh : imagCoordinates
      (Q4.mul (Q4.mul (Q4.conj (actualQFromCoordinates (actualQCoordinates (Q4.realQ μ)))) ξ)
        (actualQFromCoordinates (actualQCoordinates (Q4.realQ μ))))=μ^2 • imagCoordinates ξ := by
    rw [actualQCoordinateRoundTrip]
    funext i
    fin_cases i <;> simp [Q4.mul,Q4.conj,Q4.realQ,Q4.scale,Q4.one,imagCoordinates,Pi.smul_apply,smul_eq_mul] <;> ring
  rwa [hh] at h

theorem actualMixedCorrectionQuotient (b : ℝ→Q4) (μ : ℝ) (ξ : Q4)
    (D : ℝ→Matrix (Fin 3) (Fin 3) ℝ) (hDc : ContinuousAt D 0)
    (hb0 : b 0=Q4.zero) (hD : HasQDerivAt b (Q4.realQ μ) 0)
    (hs : ∀ i,ContDiffAt ℝ ∞ (fun t=>actualQCoordinates (b t) i) 0) :
    let u := fun t=>imagCoordinates (Q4.mul (Q4.mul (Q4.conj (b t)) ξ) (b t))
    Tendsto (fun t=>dot (matrixAct (D t) (u t)) (u t)/t^4)
      (nhdsWithin 0 (Ioi 0)) (nhds (μ^4*dot (matrixAct (D 0) (imagCoordinates ξ)) (imagCoordinates ξ))) := by
  let u := fun t=>imagCoordinates (Q4.mul (Q4.mul (Q4.conj (b t)) ξ) (b t))
  let g := fun t=>(t^2)⁻¹ • u t
  let l := nhdsWithin (0:ℝ) (Ioi 0)
  have hg : Tendsto g l (nhds (μ^2 • imagCoordinates ξ)) :=
    actualQConjugationScaledLimit b μ ξ hb0 hD hs
  have hc : Continuous (fun p : Matrix (Fin 3) (Fin 3) ℝ×Vec (Fin 3)=>dot (matrixAct p.1 p.2) p.2) := by
    unfold dot matrixAct
    fun_prop
  have ht := hc.continuousAt.tendsto.comp ((hDc.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds hg)
  have he : (fun t=>dot (matrixAct (D t) (g t)) (g t))=
      (fun t=>dot (matrixAct (D t) (u t)) (u t)/t^4) := by
    funext t
    unfold g
    rw [matrixActSmulVector,dotSmulLeft,dotSmulRight]
    by_cases h : t=0
    · simp [h]
    · field_simp [h]
  rw [Function.comp_def,he,matrixActSmulVector,dotSmulLeft,dotSmulRight] at ht
  convert ht using 1; ring

end
end HomogeneousRanders
