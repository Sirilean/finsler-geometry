import HomogeneousRanders.ActualPiecewiseSphereLength

/-! The smoothed angular distance acos(ρ<x,z>) with ρ<1 has
derivative bounded by the actual round speed even at polar
endpoints. Exact piecewise FTC and the limit ρ→1 give the
round distance lower bound for every original PiecewiseCurve. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Set Filter Topology MeasureTheory
variable {ι : Type*} [Fintype ι]

theorem actualRoundUnitDotBounds (x z : Vec ι) (hx : OnSphere x) (hz : OnSphere z) :
    -1≤dot x z ∧ dot x z≤1 := by
  have h := actualRoundCauchyAbs x z
  rw [show roundLength x=1 by simp [roundLength,show dot x x=1 from hx],
    show roundLength z=1 by simp [roundLength,show dot z z=1 from hz],mul_one] at h
  exact abs_le.mp h

theorem actualRoundAngleDerivativeBound (x z v : Vec ι)
    (hx : OnSphere x) (hz : OnSphere z) (hv : Tangent z v)
    (ρ : ℝ) (hρ0 : 0≤ρ) (hρ1 : ρ<1) :
    -(1/Real.sqrt (1-(ρ*dot x z)^2))*(ρ*dot x v)≤roundLength v := by
  let a := dot x z
  let u := x-a • z
  have hzz : dot z z=1 := hz
  have hxx : dot x x=1 := hx
  have hu : dot u u=1-a^2 := by
    unfold u
    rw [dotSubLeft,dotSubRight,dotSubRight,dotSmulRight,dotSmulLeft,
      dotSmulLeft,dotSmulRight,hxx,hzz,dotComm z x]
    dsimp [a];ring
  have huv : dot u v=dot x v := by
    unfold u
    rw [dotSubLeft,dotSmulLeft,show dot z v=0 from hv,mul_zero,sub_zero]
  have hCS := actualRoundCauchyAbs u v
  rw [huv,show roundLength u=Real.sqrt (1-a^2) by unfold roundLength;rw [hu]] at hCS
  have ha := actualRoundUnitDotBounds x z hx hz
  change -1≤a ∧ a≤1 at ha
  have ha2 : a^2≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (by linarith [ha.1] : 0≤1+a)]
  have hρsq : ρ^2<1 := by nlinarith
  have hden : 0<1-(ρ*a)^2 := by
    nlinarith [mul_le_of_le_one_right (sq_nonneg ρ) ha2]
  have hnum : 0≤1-a^2 := sub_nonneg.mpr ha2
  have hcoef : ρ*Real.sqrt (1-a^2)≤Real.sqrt (1-(ρ*a)^2) := by
    have h1 := Real.sq_sqrt hnum
    have h2 := Real.sq_sqrt hden.le
    have he : (ρ*Real.sqrt (1-a^2))^2≤(Real.sqrt (1-(ρ*a)^2))^2 := by
      rw [mul_pow,h1,h2]
      nlinarith
    nlinarith [Real.sqrt_nonneg (1-(ρ*a)^2),mul_nonneg hρ0 (Real.sqrt_nonneg (1-a^2))]
  have hvlen : 0≤roundLength v := Real.sqrt_nonneg _
  have habs : -ρ*dot x v≤Real.sqrt (1-(ρ*a)^2)*roundLength v := by
    calc
      -ρ*dot x v≤ρ*|dot x v| := by nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (dot x v)) hρ0]
      _≤ρ*(Real.sqrt (1-a^2)*roundLength v) := mul_le_mul_of_nonneg_left hCS hρ0
      _=(ρ*Real.sqrt (1-a^2))*roundLength v := by ring
      _≤Real.sqrt (1-(ρ*a)^2)*roundLength v := mul_le_mul_of_nonneg_right hcoef hvlen
  change -(1/Real.sqrt (1-(ρ*a)^2))*(ρ*dot x v)≤_
  rw [show -(1/Real.sqrt (1-(ρ*a)^2))*(ρ*dot x v)=
    (-ρ*dot x v)/Real.sqrt (1-(ρ*a)^2) by ring]
  exact (div_le_iff₀ (Real.sqrt_pos.2 hden)).2 (by simpa [mul_comm] using habs)

theorem actualRoundRegularizedAngleDeriv
    (x : Vec ι) (γ : ℝ→Vec ι) (t : ℝ) (hγ : DifferentiableAt ℝ γ t)
    (hx : OnSphere x) (hz : OnSphere (γ t)) (ρ : ℝ) (hρ0 : 0≤ρ) (hρ1 : ρ<1) :
    HasDerivAt (fun s=>Real.arccos (ρ*dot x (γ s)))
      (-(1/Real.sqrt (1-(ρ*dot x (γ t))^2))*(ρ*dot x (deriv γ t))) t := by
  have ha := actualRoundUnitDotBounds x (γ t) hx hz
  have hlt : -1<ρ*dot x (γ t) ∧ ρ*dot x (γ t)<1 := by
    constructor
    · have h := mul_le_mul_of_nonneg_left ha.1 hρ0;linarith
    · have h := mul_le_mul_of_nonneg_left ha.2 hρ0;linarith
  have h := (dotCLM x).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  have h' : HasDerivAt (fun s=>ρ*dot x (γ s)) (ρ*dot x (deriv γ t)) t := by
    simpa [dotCLM_apply,dotComm] using h.const_mul ρ
  have result := (Real.hasDerivAt_arccos (ne_of_gt hlt.1) (ne_of_lt hlt.2)).comp t h'
  exact result

end
end HomogeneousRanders
