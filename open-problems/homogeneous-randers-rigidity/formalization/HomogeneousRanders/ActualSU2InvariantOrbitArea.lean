import HomogeneousRanders.ActualSU2InvariantDeterminant

/-! The invariant support Hessian determinant is registered to the
moving physical normal frame on every actual body trajectory.
The original scalar-Jacobi pencil estimate consequently holds
for this single global integrand. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped Interval ContDiff BigOperators

theorem actualSU2CylinderOrientedFrame (θ z : ℝ) (hz : -1<z) (hz' : z<1) :
    let r := Real.sqrt (1-z^2)
    let n := bodyDirection θ z
    let e := r⁻¹ • su2BodyTheta θ z
    let f := r • su2BodyHeight θ z
    dot e e=1 ∧ dot f f=1 ∧ dot e f=0 ∧ dot n e=0 ∧ dot n f=0 ∧ su2BodyCross e f=n := by
  let r := Real.sqrt (1-z^2)
  have hr : 0<r := Real.sqrt_pos.mpr (by nlinarith)
  have hr2 : r^2=1-z^2 := Real.sq_sqrt (by nlinarith)
  obtain ⟨hU,hW,hUW,_,_,_,_⟩ := su2BodyCylinderBasis θ z hz hz'
  obtain ⟨hUU,hWW⟩ := su2NormalizedCoordinateUnits θ z hz hz'
  refine ⟨hUU,hWW,?_,?_,?_,?_⟩
  · rw [dotSmulLeft,dotSmulRight,hUW,mul_zero,mul_zero]
  · rw [dotSmulRight,hU,mul_zero]
  · rw [dotSmulRight,hW,mul_zero]
  · funext i
    fin_cases i <;> simp [su2BodyCross,imagCoordinates,imag3,Q4.cross,bodyDirection,
      su2BodyTheta,su2BodyHeight,Pi.smul_apply,smul_eq_mul] <;>
      field_simp [ne_of_gt (Real.sqrt_pos.mpr (show 0<1-z^2 by nlinarith))];
      nlinarith [congrArg (fun a=>z*a) (Real.sin_sq_add_cos_sq θ),hr2]

theorem actualSU2OrientedFrameExists (n : Vec (Fin 3)) (hn : dot n n=1) :
    ∃ e f : Vec (Fin 3), dot e e=1 ∧ dot f f=1 ∧ dot e f=0 ∧
      dot n e=0 ∧ dot n f=0 ∧ su2BodyCross e f=n := by
  obtain ⟨θ,z,hz,hz',he⟩ := actualBodyDirectionSurjective n hn
  rw [←he]
  rcases eq_or_lt_of_le hz with h|h
  · rw [←h,su2BodyDirectionAtSouth]
    refine ⟨localBasis 0,-localBasis 1,?_,?_,?_,?_,?_,?_⟩ <;>
      norm_num [dot,localBasis,su2South,su2BodyCross,imagCoordinates,imag3,Q4.cross]
    funext i
    fin_cases i <;> norm_num [su2BodyCross,imagCoordinates,imag3,Q4.cross,localBasis,su2South]
    all_goals decide
  rcases eq_or_lt_of_le hz' with h'|h'
  · rw [h',su2BodyDirectionAtNorth]
    refine ⟨localBasis 0,localBasis 1,?_,?_,?_,?_,?_,?_⟩ <;>
      norm_num [dot,localBasis,su2North,su2BodyCross,imagCoordinates,imag3,Q4.cross]
    funext i
    fin_cases i <;> norm_num [su2BodyCross,imagCoordinates,imag3,Q4.cross,localBasis,su2North]
    all_goals decide
  exact ⟨_,_,actualSU2CylinderOrientedFrame θ z h h'⟩

theorem actualSU2DetPositiveEverywhere (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (n : Vec (Fin 3)) (hn : dot n n=1) :
    0<su2AmbientHessianDet F n := by
  obtain ⟨e,f,he,hf,hef,hne,hnf,hor⟩ := actualSU2OrientedFrameExists n hn
  have hene : e≠0 := by intro h; rw [h] at he; simp [dot] at he
  have ha := actualSU2BodyHessianPositive F hF n e hn hne hene
  let a := su2BodyHessian F n e e
  let b := su2BodyHessian F n e f
  let c := su2BodyHessian F n f f
  let q := f-(b/a) • e
  have hq : dot n q=0 := by simp [q,dotSubRight,dotSmulRight,hne,hnf]
  have hqne : q≠0 := by
    intro h
    have hp := congrArg (dot f) h
    have hfe : dot f e=0 := by rwa [dotSwapActual]
    rw [show q=f-(b/a) • e from rfl,dotSubRight,dotSmulRight,hfe,hf] at hp
    simp [dot] at hp
  have hB := actualSU2BodyHessianPositive F hF n q hn hq hqne
  have heq : su2BodyHessian F n q q=c-b^2/a := by
    rw [su2HessianFrameExpansion F hF n e f q q hn he hf hef hne hnf hor]
    have hfe : dot f e=0 := by rwa [dotSwapActual]
    simp [q,dotSubRight,dotSmulRight,he,hf,hef,hfe,a,b,c]
    field_simp [ne_of_gt ha]
    ring
  rw [heq] at hB
  rw [su2AmbientDetFrame F hF n e f hn he hf hef hne hnf hor]
  change 0<a*c-b^2
  have hp := mul_pos ha hB
  have he' : a*(c-b^2/a)=a*c-b^2 := by rw [mul_sub,mul_div_cancel₀ _ (ne_of_gt ha)]
  rwa [he'] at hp

theorem actualSU2OrbitDetRegistration (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hAtlas : HasAtlas (ι:=QIndex 1) 3)
    (n : SU2BodySphere) (γ : ℝ → Vec (QIndex 1)) (hγ : UnitGeodesic 3 F γ)
    (hγ0 : γ 0=baseX (by decide : 1≤1))
    (hN0 : roundUnitMomentum F (γ 0) (deriv γ 0)=su2BodyRightLinear (γ 0) n.val)
    (e f : Vec (Fin 3)) (he : dot e e=1) (hf : dot f f=1)
    (hef : dot e f=0) (hne : dot n.val e=0) (hnf : dot n.val f=0)
    (hor : su2BodyCross e f=n.val) (t : ℝ) :
    su2AmbientHessianDet F (actualSU2BodyFlow F hF hAtlas t n).val=
      su2BodyDetAlong F γ n.val e f t := by
  rw [actualSU2BodyFlowRepresentation F hF hAtlas n γ hγ hγ0 hN0 t]
  obtain ⟨hN,hE,hF',hEF,hNE,hNF,hcross⟩ :=
    actualSU2MovingFramePairings (γ t) (hγ.2.1 t).1 n.val e f
      n.property he hf hef hne hnf hor
  rw [su2AmbientDetFrame F hF _ _ _ hN hE hF' hEF hNE hNF hcross]
  unfold su2BodyDetAlong
  dsimp only
  rw [actualSU2BodyHessianSymmetric F _ (mixedConjugation (getQ1 (γ t)) f) (mixedConjugation (getQ1 (γ t)) e) hN]
  ring

theorem actualSU2InvariantOrbitAreaLower (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hN : NormalizedScalar F) (n : SU2BodySphere) :
    (1/Real.pi)*(∫ t in (0:ℝ)..Real.pi,
      Real.sqrt (su2AmbientHessianDet F (actualSU2BodyFlow F hF hN.1.1 t n).val))≥1 := by
  obtain ⟨γ,hγ,hγ0,hN0⟩ := actualSU2InitialBodyGeodesic F hN.1.1 n
  obtain ⟨e,f,he,hf,hef,hne,hnf,hor⟩ := actualSU2OrientedFrameExists n.val n.property
  have h := actualSU2OrbitAreaLowerFromGramPencil F hF hN.1 γ hγ hγ0 n.val e f
    n.property he hf hef hne hnf hor hN0 (hN.2 γ hγ)
  have heq : (fun t => Real.sqrt (su2AmbientHessianDet F
        (actualSU2BodyFlow F hF hN.1.1 t n).val))=
      (fun t => Real.sqrt (su2BodyDetAlong F γ n.val e f t)) := by
    funext t
    rw [actualSU2OrbitDetRegistration F hF hN.1.1 n γ hγ hγ0 hN0 e f he hf
      hef hne hnf hor t]
  simpa [heq] using h

end
end HomogeneousRanders
