import HomogeneousRanders.ActualSU2CriticalExtrema

/-! Critical support phases in a non-antipodal endpoint case.
Their imaginary parts identify one axis; the two distinct
extremal support values sum to two. The common first endpoint
remains a separate global geometric obligation. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem su2PhaseScalar (v : Vec (Fin 3)) (t : ℝ) :
    (qUnitPhase (imag3 v) t).r=Real.cos t := by
  simp [qUnitPhase,Q4.add,Q4.realQ,Q4.one,Q4.scale,imag3]

theorem su2PhaseImaginary (v : Vec (Fin 3)) (t : ℝ) :
    imagCoordinates (qUnitPhase (imag3 v) t)=Real.sin t • v := by
  funext i
  fin_cases i <;> simp [imagCoordinates,qUnitPhase,Q4.add,Q4.realQ,Q4.one,Q4.scale,imag3,
    Pi.smul_apply,smul_eq_mul]

theorem su2AngleSamePhase (h k : ℝ) (hh : 0<h) (hh2 : h<2)
    (hk : 0<k) (hk2 : k<2)
    (hc : Real.cos (Real.pi*h)=Real.cos (Real.pi*k))
    (hs : Real.sin (Real.pi*h)=Real.sin (Real.pi*k)) : h=k := by
  have hcos : Real.cos (Real.pi*h-Real.pi*k)=1 := by
    rw [Real.cos_sub,hc,hs]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi*k)]
  have hlo : -(2*Real.pi)<Real.pi*h-Real.pi*k := by
    nlinarith [mul_pos Real.pi_pos hh,mul_pos Real.pi_pos (sub_pos.mpr hk2)]
  have hhi : Real.pi*h-Real.pi*k<2*Real.pi := by
    nlinarith [mul_pos Real.pi_pos hk,mul_pos Real.pi_pos (sub_pos.mpr hh2)]
  have he := (Real.cos_eq_one_iff_of_lt_of_lt hlo hhi).mp hcos
  exact mul_left_cancel₀ (ne_of_gt Real.pi_pos) (sub_eq_zero.mp he)

theorem su2AngleOppositePhase (h k : ℝ) (hh : 0<h) (hh2 : h<2)
    (hk : 0<k) (hk2 : k<2)
    (hc : Real.cos (Real.pi*h)=Real.cos (Real.pi*k))
    (hs : Real.sin (Real.pi*h)= -Real.sin (Real.pi*k)) : h+k=2 := by
  have h' := su2AngleSamePhase h (2-k) hh hh2 (by linarith) (by linarith)
  have he : Real.pi*(2-k)=-(Real.pi*k)+2*Real.pi := by ring
  have hcos : Real.cos (Real.pi*h)=Real.cos (Real.pi*(2-k)) := by
    rw [he,Real.cos_add_two_pi,Real.cos_neg,hc]
  have hsin : Real.sin (Real.pi*h)=Real.sin (Real.pi*(2-k)) := by
    rw [he,Real.sin_add_two_pi,Real.sin_neg,hs]
  linarith [h' hcos hsin]

theorem su2DistinctCriticalPhases (v w : Vec (Fin 3)) (h k : ℝ)
    (hh : 0<h) (hh2 : h<2)
    (hk : 0<k) (hk2 : k<2) (hne : h≠k) (a : Q4)
    (ha : imagCoordinates a≠0)
    (he : qUnitPhase (imag3 v) (Real.pi*h)=a)
    (he' : qUnitPhase (imag3 w) (Real.pi*k)=a) :
    w= -v ∧ h+k=2 := by
  have hc : Real.cos (Real.pi*h)=Real.cos (Real.pi*k) := by
    rw [←su2PhaseScalar v,he,←su2PhaseScalar w,he']
  have hi : Real.sin (Real.pi*h) • v=Real.sin (Real.pi*k) • w := by
    rw [←su2PhaseImaginary v,he,←su2PhaseImaginary w,he']
  have hsne : Real.sin (Real.pi*h)≠0 := by
    intro hs
    apply ha
    rw [←he,su2PhaseImaginary,hs,zero_smul]
  have hx := Real.sin_sq_add_cos_sq (Real.pi*h)
  have hy := Real.sin_sq_add_cos_sq (Real.pi*k)
  rw [hc] at hx
  have heq : (Real.sin (Real.pi*h)-Real.sin (Real.pi*k))*
      (Real.sin (Real.pi*h)+Real.sin (Real.pi*k))=0 := by nlinarith
  rcases mul_eq_zero.mp heq with hs|hs
  · exact False.elim (hne (su2AngleSamePhase h k hh hh2 hk hk2 hc (sub_eq_zero.mp hs)))
  have hsin : Real.sin (Real.pi*h)= -Real.sin (Real.pi*k) := by linarith
  have hsin' : Real.sin (Real.pi*k)= -Real.sin (Real.pi*h) := by linarith
  have hvw : Real.sin (Real.pi*h) • v=Real.sin (Real.pi*h) • (-w) := by
    rwa [hsin',neg_smul,←smul_neg] at hi
  have h' : v= -w := (smul_right_injective _ hsne) hvw
  exact ⟨by rw [h',neg_neg],su2AngleOppositePhase h k hh hh2 hk hk2 hc hsin⟩

theorem actualSU2NonantipodalExtremalValues (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (a : Vec (QIndex 1))
    (hEnd : ∀ γ, UnitGeodesic 3 F γ → γ 0=baseX (by decide : 1≤1) →
      γ Real.pi=a ∧ ∀ t, 0<t → t≤Real.pi → γ t≠baseX (by decide : 1≤1))
    (ha : imagCoordinates (getQ1 a)≠0) :
    ∃ v : Vec (Fin 3), dot v v=1 ∧
      bodySupport F v<bodySupport F (-v) ∧
      bodySupport F v+bodySupport F (-v)=2 ∧
      ∀ u, dot u u=1 → bodySupport F v≤bodySupport F u ∧
        bodySupport F u≤bodySupport F (-v) := by
  obtain ⟨u,w,hu,hw,huc,hwc,hbounds⟩ := actualSU2SupportCriticalExtrema F
  have hun : dot (-u) (-u)=1 := by simpa [dot] using hu
  obtain ⟨huPos,huBnd,hue⟩ := actualSU2CriticalEndpoint F hF hAtlas a hEnd u hu huc
  obtain ⟨hwPos,hwBnd,hwe⟩ := actualSU2CriticalEndpoint F hF hAtlas a hEnd w hw hwc
  have hne : bodySupport F u≠bodySupport F w := by
    intro h
    have hconst : ∀ z, dot z z=1 → bodySupport F z=bodySupport F u := by
      intro z hz
      obtain ⟨hlo,hhi⟩ := hbounds z hz
      rw [←h] at hhi
      exact le_antisymm hhi hlo
    have hcrit := su2BodyExtremalGradientZero F (-u) hun (Or.inl (fun z hz => by
      rw [hconst z hz,hconst (-u) hun]))
    obtain ⟨_,_,hne'⟩ := actualSU2CriticalEndpoint F hF hAtlas a hEnd (-u) hun hcrit
    rw [hconst (-u) hun] at hne'
    have hsi : Real.sin (Real.pi*bodySupport F u)≠0 := by
      intro hz
      apply ha
      rw [←hue,su2PhaseImaginary,hz,zero_smul]
    have hev : Real.sin (Real.pi*bodySupport F u) • u=
      Real.sin (Real.pi*bodySupport F u) • (-u) := by
      rw [←su2PhaseImaginary u,hue,←su2PhaseImaginary (-u),hne']
    have huu := (smul_right_injective _ hsi) hev
    have hdot := congrArg (fun z => dot u z) huu
    dsimp only at hdot
    rw [hu,show dot u (-u)= -dot u u by simp [dot],hu] at hdot
    norm_num at hdot
  have hs := su2DistinctCriticalPhases u w _ _ huPos huBnd hwPos hwBnd hne
    (getQ1 a) ha hue hwe
  refine ⟨u,hu,?_,?_,?_⟩
  · rw [←hs.1]
    exact lt_of_le_of_ne (hbounds u hu).2 hne
  · rw [←hs.1]
    exact hs.2
  · rw [←hs.1]
    exact hbounds

end
end HomogeneousRanders
