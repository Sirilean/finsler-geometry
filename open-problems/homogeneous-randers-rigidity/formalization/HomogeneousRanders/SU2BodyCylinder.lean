import HomogeneousRanders.ActualSU2Euler

/-! The actual longitude-height cylinder on the body two-sphere.
The exact tangent basis, metric and cross-product identities
give the Hamilton equations in these coordinates. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators

def su2BodyTheta (θ z : ℝ) : Vec (Fin 3) :=
  fun i => if i.val=0 then -Real.sqrt (1-z^2)*Real.sin θ
    else if i.val=1 then Real.sqrt (1-z^2)*Real.cos θ else 0

def su2BodyHeight (θ z : ℝ) : Vec (Fin 3) :=
  fun i => if i.val=0 then -z/Real.sqrt (1-z^2)*Real.cos θ
    else if i.val=1 then -z/Real.sqrt (1-z^2)*Real.sin θ else 1

theorem su2BodyDirectionUnit (θ z : ℝ) (hz : -1<z) (hz' : z<1) :
    dot (bodyDirection θ z) (bodyDirection θ z)=1 := by
  have h := Real.sq_sqrt (show 0≤1-z^2 by nlinarith)
  have hr := Real.sin_sq_add_cos_sq θ
  simp [bodyDirection,dot,Fin.sum_univ_succ]
  nlinarith [congrArg (fun u => u*(Real.sqrt (1-z^2))^2) hr]

theorem su2BodyThetaDerivative (θ z : ℝ) :
    HasDerivAt (fun r => bodyDirection r z) (su2BodyTheta θ z) θ := by
  apply hasDerivAt_pi.2
  intro i
  fin_cases i
  · simpa [bodyDirection,su2BodyTheta,neg_mul, mul_neg] using
      (Real.hasDerivAt_cos θ).const_mul (Real.sqrt (1-z^2))
  · simpa [bodyDirection,su2BodyTheta] using
      (Real.hasDerivAt_sin θ).const_mul (Real.sqrt (1-z^2))
  · exact hasDerivAt_const θ z

theorem su2BodyHeightDerivative (θ z : ℝ) (hz : -1<z) (hz' : z<1) :
    HasDerivAt (fun r => bodyDirection θ r) (su2BodyHeight θ z) z := by
  have hp : 0<1-z^2 := by nlinarith
  have hr := ((hasDerivAt_const z (1:ℝ)).sub ((hasDerivAt_id z).pow 2)).sqrt (ne_of_gt hp)
  have hr' : HasDerivAt (fun r : ℝ => Real.sqrt (1-r^2)) (-z/Real.sqrt (1-z^2)) z := by
    convert hr using 1
    simp only [Pi.sub_apply,Pi.pow_apply,id_eq]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hp)]
    ring
  apply hasDerivAt_pi.2
  intro i
  fin_cases i
  · simpa [bodyDirection,su2BodyHeight] using hr'.mul_const (Real.cos θ)
  · simpa [bodyDirection,su2BodyHeight] using hr'.mul_const (Real.sin θ)
  · exact hasDerivAt_id z

theorem su2BodyCylinderBasis (θ z : ℝ) (hz : -1<z) (hz' : z<1) :
    let n := bodyDirection θ z
    let u := su2BodyTheta θ z
    let w := su2BodyHeight θ z
    let r := Real.sqrt (1-z^2)
    dot n u=0 ∧ dot n w=0 ∧ dot u w=0 ∧ dot u u=r^2 ∧
      dot w w=(r^2)⁻¹ ∧
      su2BodyCross n u=r^2 • w ∧ su2BodyCross n w= -(r^2)⁻¹ • u := by
  let r := Real.sqrt (1-z^2)
  have hr : 0<r := Real.sqrt_pos.mpr (by nlinarith)
  have hr2 : r^2=1-z^2 := Real.sq_sqrt (by nlinarith)
  have htr := Real.sin_sq_add_cos_sq θ
  dsimp only
  constructor
  · simp [dot,bodyDirection,su2BodyTheta,Fin.sum_univ_succ]
    ring
  constructor
  · simp [dot,bodyDirection,su2BodyHeight,Fin.sum_univ_succ]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (show 0 < 1-z^2 by nlinarith))]
    nlinarith [congrArg (fun b => z*b) htr]
  constructor
  · simp [dot,su2BodyTheta,su2BodyHeight,Fin.sum_univ_succ]
    ring
  constructor
  · simp [dot,su2BodyTheta,Fin.sum_univ_succ]
    nlinarith [congrArg (fun b => r^2*b) htr]
  constructor
  · simp [dot,su2BodyHeight,Fin.sum_univ_succ]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (show 0 < 1-z^2 by nlinarith))]
    nlinarith [congrArg (fun b => z^2*b) htr]
  constructor
  · funext i
    fin_cases i <;> simp [su2BodyCross,imagCoordinates,imag3,Q4.cross,bodyDirection,su2BodyTheta,su2BodyHeight]
    · field_simp [ne_of_gt (Real.sqrt_pos.mpr (show 0 < 1-z^2 by nlinarith))]
    · field_simp [ne_of_gt (Real.sqrt_pos.mpr (show 0 < 1-z^2 by nlinarith))]
    · nlinarith [congrArg (fun b => r^2*b) htr]
  · funext i
    fin_cases i <;> simp [su2BodyCross,imagCoordinates,imag3,Q4.cross,bodyDirection,su2BodyTheta,su2BodyHeight]
    · field_simp [ne_of_gt (Real.sqrt_pos.mpr (show 0 < 1-z^2 by nlinarith))]
      nlinarith [congrArg (fun b => Real.sin θ*b) hr2]
    · field_simp [ne_of_gt (Real.sqrt_pos.mpr (show 0 < 1-z^2 by nlinarith))]
      nlinarith [congrArg (fun b => Real.cos θ*b) hr2]
    · ring

end
end HomogeneousRanders
