import HomogeneousRanders.ActualSU2ScalarHessianSupport

/-! The actual integral normalization fixes the remaining constant
by an explicit elementary primitive, then the original quaternionic
unit-covector conclusion gives the strict wind and uniqueness. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped Interval BigOperators
open Filter Topology Set MeasureTheory

theorem affineBodyLongitudeIntegral (c : ℝ) (w : Vec (Fin 3)) (z : ℝ) :
    (∫ θ in (0:ℝ)..(2*Real.pi), c+dot w (bodyDirection θ z))=
      (2*Real.pi)*(c+w 2*z) := by
  let A := w 0*Real.sqrt (1-z^2)
  let B := w 1*Real.sqrt (1-z^2)
  let C := c+w 2*z
  let p := fun θ : ℝ => C*θ+A*Real.sin θ-B*Real.cos θ
  have hd : ∀ θ, HasDerivAt p (c+dot w (bodyDirection θ z)) θ := by
    intro θ
    have h := (((hasDerivAt_id θ).const_mul C).add
      ((Real.hasDerivAt_sin θ).const_mul A)).sub
      ((Real.hasDerivAt_cos θ).const_mul B)
    convert h using 1
    simp [dot,bodyDirection,Fin.sum_univ_succ,A,B,C]
    ring
  have hc : Continuous p := by unfold p; fun_prop
  have hD : Continuous (fun θ => c+dot w (bodyDirection θ z)) := by
    unfold dot
    simp [Fin.sum_univ_succ,bodyDirection]
    fun_prop
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (by positivity : (0:ℝ)<2*Real.pi) (fun θ hθ => hd θ)
    (hD.intervalIntegrable _ _)
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [hI]
  simp [p,C,Real.sin_two_pi,Real.cos_two_pi]
  ring

theorem affineBodyLatitudeIntegral (c a : ℝ) :
    (∫ z in (-1:ℝ)..1, (2*Real.pi)*(c+a*z))=4*Real.pi*c := by
  let p := fun z : ℝ => 2*Real.pi*(c*z+a*z^2/2)
  have hd : ∀ z, HasDerivAt p (2*Real.pi*(c+a*z)) z := by
    intro z
    convert (((hasDerivAt_id z).const_mul c).add
      (((hasDerivAt_id z).pow 2).const_mul a |>.div_const 2)).const_mul
        (2*Real.pi) using 1; simp only [id_eq]; ring
  have hc : Continuous p := by unfold p; fun_prop
  have hdC : Continuous (fun z => (2*Real.pi)*(c+a*z)) := by fun_prop
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (by norm_num : (-1:ℝ)<1) (fun z hz => hd z) (hdC.intervalIntegrable _ _)
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [hI]
  unfold p
  ring

theorem actualSU2AffineBodyArea (F : SphereMetric (QIndex 1))
    (c : ℝ) (w : Vec (Fin 3))
    (h : ∀ n, dot n n=1 → bodySupport F n=c+dot w n) :
    bodyAreaIntegral F=4*Real.pi*c := by
  unfold bodyAreaIntegral
  calc
    _ = ∫ z in (-1:ℝ)..1, (2*Real.pi)*(c+w 2*z) := by
      apply intervalIntegral.integral_congr
      intro z hz
      have hz' : z∈Icc (-1:ℝ) 1 := by
        simpa [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] using hz
      dsimp only
      rw [show (fun θ => bodySupport F (bodyDirection θ z))=
          (fun θ => c+dot w (bodyDirection θ z)) from
        funext (fun θ => h _ (su2BodyDirectionUnitClosed θ z hz'.1 hz'.2))]
      exact affineBodyLongitudeIntegral c w z
    _ = _ := affineBodyLatitudeIntegral c (w 2)

theorem actualSU2AffineNormalizedBodySupport (F : SphereMetric (QIndex 1))
    (c : ℝ) (w : Vec (Fin 3))
    (h : ∀ n, dot n n=1 → bodySupport F n=c+dot w n)
    (harea : bodyAreaIntegral F=4*Real.pi) :
    ∀ n, dot n n=1 → bodySupport F n=1+dot w n := by
  have he := actualSU2AffineBodyArea F c w h
  rw [harea] at he
  have hc : c=1 := by
    have hh : 4*Real.pi*c=4*Real.pi*1 := by linarith
    exact mul_left_cancel₀ (show 4*Real.pi≠0 by positivity) hh
  simpa [hc] using h

theorem actualSU2NormalizedSupportConclusion (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (w : Vec (Fin 3))
    (h : ∀ n, dot n n=1 → bodySupport F n=1+dot w n) :
    QuaternionicConclusion F := by
  apply quaternionicConclusionFromUnitFormula (by decide : 1≤1) F
    (imag3 w) (imag3Imaginary w)
  intro x p hx hp hpn
  let V := Q4.mul (Q4.conj (getQ1 x)) (getQ1 p)
  have hV : Q4.Imaginary V := by
    change (Q4.mul (Q4.conj (getQ1 x)) (getQ1 p)).r=0
    rw [show (Q4.mul (Q4.conj (getQ1 x)) (getQ1 p)).r=Q4.ip (getQ1 x) (getQ1 p) by
      simp [Q4.mul,Q4.conj,Q4.ip] ]
    rwa [←getQ1Pairing]
  have hN : Q4.sqNorm V=1 := by
    unfold V
    rw [Q4.sqNormMul,Q4.sqNormConj,getQ1Norm,getQ1Norm,show dot x x=1 from hx,hpn,one_mul]
  have hU : dot (imagCoordinates V) (imagCoordinates V)=1 := by
    rw [imagCoordinatesNorm V hV,hN]
  rw [su2BodySupportActual F hF x p hx hp,h _ hU]
  have hM : qHerm (fromReal x) (fromReal p)=V := by
    simp [qHerm,qSum,V,getQ1]
  have hw : imagCoordinates (imag3 w)=w := by
    funext i
    fin_cases i <;> simp [imagCoordinates,imag3]
  rw [←qMomentPairingActual,hM,dotSwapActual,←hw,imaginaryPairingCoordinates V
    (imag3 w) hV (imag3Imaginary w),hw]

theorem actualSU2ScalarHessianNormalizedConclusion (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F)
    (hB : ∀ n : Vec (Fin 3), dot n n=1 → ∃ c : ℝ,
      ∀ a b, dot n a=0 → dot n b=0 → su2BodyHessian F n a b=c*dot a b)
    (harea : bodyAreaIntegral F=4*Real.pi) :
    QuaternionicConclusion F := by
  obtain ⟨c,w,h⟩ := actualSU2ScalarHessianGlobalSupport F hF hB
  exact actualSU2NormalizedSupportConclusion F hF w
    (actualSU2AffineNormalizedBodySupport F c w h harea)

end
end HomogeneousRanders
