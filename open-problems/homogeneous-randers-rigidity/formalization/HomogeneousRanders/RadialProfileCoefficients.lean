import HomogeneousRanders.ActualMixedInvariantRegion

/-! On each actual radius, both the radial Hamiltonian coefficient
c and the radial gradient coefficient are constant. The equal
radius identity is differentiated along the true scaled rays. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ContDiff

theorem radialCenteredDerivativeEqualRadius {k : ℕ}
    (hk : 2≤k) (F : SphereMetric (QIndex k))
    (ψ : ℝ → ℝ) (w : Vec (Fin 3))
    (hrad : ∀ v : Vec (Fin 3), dot v v<1 →
      phiFromSupport hk F v=ψ (roundLength v)+dot w v)
    (a b : Vec (Fin 3)) (ha : dot a a<1) (hb : dot b b=dot a a) :
    dot a (phiGrad hk F a-w)=dot b (phiGrad hk F b-w) := by
  have hb1 : dot b b<1 := hb.trans_lt ha
  have hneara : ∀ᶠ t : ℝ in nhds 1, dot (t • a) (t • a)<1 := by
    have hcont : Continuous (fun t : ℝ => dot (t • a) (t • a)) := by unfold dot; fun_prop
    exact (hcont.continuousAt (x := (1:ℝ))).eventually (gt_mem_nhds (by simpa using ha))
  have hnearb : ∀ᶠ t : ℝ in nhds 1, dot (t • b) (t • b)<1 := by
    have hcont : Continuous (fun t : ℝ => dot (t • b) (t • b)) := by unfold dot; fun_prop
    exact (hcont.continuousAt (x := (1:ℝ))).eventually (gt_mem_nhds (by simpa using hb1))
  have he : (fun t : ℝ => phiFromSupport hk F (t • a)-dot w (t • a)) =ᶠ[nhds 1]
      (fun t => phiFromSupport hk F (t • b)-dot w (t • b)) := by
    filter_upwards [hneara,hnearb] with t hta htb
    have hl : roundLength (t • a)=roundLength (t • b) := by
      unfold roundLength
      simp only [dotSmulLeft,dotSmulRight,hb]
    rw [hrad _ hta,hrad _ htb,hl]
    ring
  have hder : ∀ v : Vec (Fin 3), dot v v<1 →
      HasDerivAt (fun t : ℝ => phiFromSupport hk F (t • v)-dot w (t • v))
        (dot v (phiGrad hk F v-w)) 1 := by
    intro v hv
    have hline : HasDerivAt (fun t : ℝ => t • v) v 1 := by
      simpa using (hasDerivAt_id (1:ℝ)).smul_const v
    have hφ := (mixedProfileSmoothAt hk F v hv).differentiableAt (by simp)
    have h1 := hφ.hasFDerivAt.comp_hasDerivAt_of_eq (1:ℝ) hline (by simp)
    have h2 := (dotCLM w).hasFDerivAt.comp_hasDerivAt (1:ℝ) hline
    have h := h1.sub h2
    convert h using 1
    simp only [dotCLM_apply]
    rw [phiGradientPairing,dotSubRight]
  exact (hder a ha).unique ((hder b hb1).congr_of_eventuallyEq he)

theorem phiCEqualRadiusActual {k : ℕ} (hk : 2≤k)
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (hscalar : ∀ v : Vec (Fin 3), dot v v<1 →
      ∃ d : ℝ, mixedD hk F v=d • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (a b : Vec (Fin 3)) (ha : dot a a<1) (hb : dot b b=dot a a) :
    phiC hk F a=phiC hk F b := by
  obtain ⟨ψ,w,_,hrad⟩ := actualRadialSupport k hk F hF hscalar
  have hd := radialCenteredDerivativeEqualRadius hk F ψ w hrad a b ha hb
  have hr : roundLength a=roundLength b := by unfold roundLength; rw [hb]
  have hφa := hrad a ha
  have hφb := hrad b (hb.trans_lt ha)
  unfold phiC
  rw [dotSubRight,dotSubRight] at hd
  rw [hφa,hφb,hr,dotSwapActual w a,dotSwapActual w b]
  linarith

theorem radialGradientCoefficientCommon {k : ℕ} (hk : 2≤k)
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (hscalar : ∀ v : Vec (Fin 3), dot v v<1 →
      ∃ d : ℝ, mixedD hk F v=d • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (a : Vec (Fin 3)) (ha : dot a a<1) :
    ∃ d : ℝ, ∀ b : Vec (Fin 3), dot b b=dot a a →
      phiGrad hk F b=phiGrad hk F 0+d • b := by
  by_cases ha0 : a=0
  · refine ⟨0,?_⟩
    intro b hb
    have hb0 : b=0 := roundDotSelfZero b (by simpa [ha0,dot] using hb)
    simp [hb0]
  · let w := phiGrad hk F 0
    obtain ⟨d,hd⟩ := actualRadialPhiGradient hk F hF hscalar a ha ha0
    let ψ := fun r : ℝ => phiFromSupport hk F (r • localBasis (0:Fin 3))-
      dot (r • localBasis (0:Fin 3)) w
    have hrad : ∀ b : Vec (Fin 3), dot b b<1 →
        phiFromSupport hk F b=ψ (roundLength b)+dot w b := by
      intro b hb
      by_cases hb0 : b=0
      · simp [hb0,ψ,dot,roundLength]
      · let r := roundLength b
        have hr : 0<r := roundLengthPositive b hb0
        have hr2 : r^2=dot b b := Real.sq_sqrt (roundDotSelfNonneg b)
        have hr1 : r<1 := by nlinarith
        have he : roundLength (r • localBasis (0:Fin 3))=r := by
          unfold roundLength
          rw [dotSmulLeft,dotSmulRight,localBasisUnit,mul_one,←sq,Real.sqrt_sq_eq_abs,abs_of_pos hr]
        have h := actualRadialProfileEqualRadius hk F hF hscalar _ b r hr hr1 he rfl
        change phiFromSupport hk F b-dot b w=ψ r at h
        rw [dotSwapActual w b]
        linarith
    refine ⟨d,?_⟩
    intro b hb
    have hb0 : b≠0 := by
      intro h
      rw [h] at hb
      exact (ne_of_gt (roundDotSelfPositive a ha0)) (by simpa [dot] using hb.symm)
    obtain ⟨e,he⟩ := actualRadialPhiGradient hk F hF hscalar b (hb.trans_lt ha) hb0
    have h := radialCenteredDerivativeEqualRadius hk F ψ w hrad a b ha hb
    change dot a (phiGrad hk F a-w)=dot b (phiGrad hk F b-w) at h
    rw [hd,he,dotSmulRight,dotSmulRight,hb] at h
    have hde : d=e := mul_right_cancel₀ (ne_of_gt (roundDotSelfPositive a ha0)) h
    rw [←hde] at he
    exact eq_add_of_sub_eq' he

end
end HomogeneousRanders
