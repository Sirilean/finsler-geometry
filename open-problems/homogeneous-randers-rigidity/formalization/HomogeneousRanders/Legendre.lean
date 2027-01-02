import HomogeneousRanders.SpAction
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import HomogeneousRanders.MixedHessian

/-!
# Support maximizers, differentiation and the Legendre inverse bridge

These are analytical deductions from actual compactness/differentiability
and the raw Finsler support set. Compactness of each tangent round sphere
and smoothness of the support function must be proved separately; they
are not assumptions in the main theorem Goal.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators

def supportSet {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p : Vec ι) : Set ℝ :=
  {z | ∃ y : Vec ι, Tangent x y ∧ F.F x y≤1 ∧ z=dot p y}

theorem supportSetNonempty {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p : Vec ι) (hx : OnSphere x) :
    (supportSet F x p).Nonempty := by
  refine ⟨0,0,?_,?_,?_⟩
  · simp [Tangent,dot]
  · rw [F.zero x hx]; norm_num
  · simp [dot]

theorem pairingLeSupport {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p y : Vec ι)
    (hb : BddAbove (supportSet F x p))
    (hy : Tangent x y) (hF : F.F x y≤1) :
    dot p y≤support F.F x p := by
  change dot p y≤sSup (supportSet F x p)
  exact le_csSup hb ⟨y,hy,hF,rfl⟩

theorem roundDotSelfPositive {ι : Type*} [Fintype ι] (x : Vec ι) (hn : x≠0) :
    0<dot x x := by
  exact lt_of_le_of_ne (roundDotSelfNonneg x) (fun h => hn (roundDotSelfZero x h.symm))

theorem roundLengthPositive {ι : Type*} [Fintype ι] (x : Vec ι) (hn : x≠0) :
    0<roundLength x := Real.sqrt_pos.2 (roundDotSelfPositive x hn)

theorem dotSmulLeft {ι : Type*} [Fintype ι] (p u : Vec ι) (s : ℝ) :
    dot (s • u) p=s*dot u p := by
  calc
    _=dot p (s • u) := dotComm _ _
    _=s*dot p u := dotSmulRight _ _ _
    _=_ := by rw [dotComm]

theorem tangentScaled {ι : Type*} [Fintype ι]
    (x y : Vec ι) (s : ℝ) (hy : Tangent x y) :
    Tangent x (s • y) := by
  unfold Tangent at hy ⊢
  rw [dotSmulRight,hy,mul_zero]

theorem normalizedRoundDirection {ι : Type*} [Fintype ι]
    (y : Vec ι) (hy : y≠0) :
    dot ((roundLength y)⁻¹ • y) ((roundLength y)⁻¹ • y)=1 := by
  have hpos := roundLengthPositive y hy
  have hsq : (roundLength y)^2=dot y y :=
    Real.sq_sqrt (roundDotSelfNonneg y)
  rw [dotSmulLeft,dotSmulRight,← hsq]
  field_simp [ne_of_gt hpos]

theorem scaledNormalizedDirection {ι : Type*} [Fintype ι]
    (y : Vec ι) (hy : y≠0) :
    roundLength y • ((roundLength y)⁻¹ • y)=y := by
  rw [smul_smul,mul_inv_cancel₀ (ne_of_gt (roundLengthPositive y hy)),one_smul]

/-- A real positive uniform lower bound on the round unit tangent
sphere becomes the desired coercive bound on the whole tangent fibre. -/
theorem tangentLowerBound {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x y : Vec ι) (hx : OnSphere x)
    (hy : Tangent x y) (c : ℝ)
    (h : ∀ z, Tangent x z → dot z z=1 → c≤F.F x z) :
    c*roundLength y≤F.F x y := by
  by_cases hz : y=0
  · subst y
    rw [F.zero x hx]
    simp [roundLength,dot]
  · let r:=roundLength y
    let z:=r⁻¹ • y
    have hr : 0<r := roundLengthPositive y hz
    have hzt : Tangent x z := tangentScaled x y r⁻¹ hy
    have hzu : dot z z=1 := normalizedRoundDirection y hz
    have hyr : r • z=y := scaledNormalizedDirection y hz
    have hF := F.posHomogeneous x z r hx hzt hr
    rw [hyr] at hF
    have hl := mul_le_mul_of_nonneg_left (h z hzt hzu) hr.le
    rw [hF]
    simpa [mul_comm] using hl

/-- Genuine minimum argument. Compactness and continuity are actual
properties to be established for the round tangent sphere. -/
theorem positiveLowerFromCompact {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x : Vec ι) (hx : OnSphere x)
    (hc : IsCompact {y : Vec ι | Tangent x y ∧ dot y y=1})
    (hne : ({y : Vec ι | Tangent x y ∧ dot y y=1} : Set (Vec ι)).Nonempty)
    (hcont : ContinuousOn (F.F x) {y : Vec ι | Tangent x y ∧ dot y y=1}) :
    ∃ c : ℝ, 0<c ∧ ∀ y, Tangent x y → dot y y=1 → c≤F.F x y := by
  obtain ⟨y,hy,hmin⟩ := hc.exists_isMinOn hne hcont
  have hyn : y≠0 := by
    intro hy0
    rw [hy0] at hy
    simpa [dot] using hy.2
  exact ⟨F.F x y,F.positive x y hx hy.1 hyn,
    fun z hz hz1 => hmin ⟨hz,hz1⟩⟩

/-- Component-wise Cauchy bound from nonnegative sum of squares. -/
theorem componentAbsLeRoundLength {ι : Type*} [Fintype ι]
    (y : Vec ι) (i : ι) : |y i|≤roundLength y := by
  classical
  have hy : y i*y i≤dot y y := by
    unfold dot
    exact Finset.single_le_sum (fun j hj => mul_self_nonneg (y j)) (Finset.mem_univ i)
  have hr : 0≤roundLength y := Real.sqrt_nonneg _
  have hsq : (roundLength y)^2=dot y y := Real.sq_sqrt (roundDotSelfNonneg y)
  rw [abs_le]
  constructor
  · by_contra! h
    have hp : 0<(-y i-roundLength y)*(-y i+roundLength y) :=
      mul_pos (by linarith) (by linarith)
    nlinarith
  · by_contra! h
    have hp : 0<(y i-roundLength y)*(y i+roundLength y) :=
      mul_pos (by linarith) (by linarith)
    nlinarith

/-- Boundedness of the actual support set from the actual norm
coercivity. No compactness conclusion is assumed here. -/
theorem supportBoundedFromCoercive {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p : Vec ι)
    (c : ℝ) (hc : 0<c)
    (h : ∀ y, Tangent x y → c*roundLength y≤F.F x y) :
    BddAbove (supportSet F x p) := by
  refine ⟨∑ i, |p i| *(1/c),?_⟩
  intro z hz
  rcases hz with ⟨y,hy,hFy,rfl⟩
  have hr : roundLength y≤1/c :=
    (le_div_iff₀ hc).2 (by linarith [h y hy])
  unfold dot
  apply Finset.sum_le_sum
  intro i hi
  calc
    p i*y i ≤ |p i*y i| := le_abs_self _
    _= |p i| * |y i| := abs_mul _ _
    _≤ |p i| *(1/c) :=
      mul_le_mul_of_nonneg_left ((componentAbsLeRoundLength y i).trans hr) (abs_nonneg _)

/-- An explicit unit vector gives the support a strictly positive
lower bound, using only actual norm homogeneity. -/
theorem supportPositiveAtTangent {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p : Vec ι) (hx : OnSphere x)
    (hp : Tangent x p) (hpn : p≠0)
    (hb : BddAbove (supportSet F x p)) : 0<support F.F x p := by
  let t := (F.F x p)⁻¹
  have ht : 0<t := inv_pos.mpr (F.positive x p hx hp hpn)
  have hunit : F.F x (t • p)=1 := by
    rw [F.posHomogeneous x p t hx hp ht]
    exact inv_mul_cancel₀ (ne_of_gt (F.positive x p hx hp hpn))
  have hle := pairingLeSupport F x p (t • p) hb (tangentScaled x p t hp) hunit.le
  rw [dotSmulRight] at hle
  exact (mul_pos ht (roundDotSelfPositive p hpn)).trans_le hle

/-- A maximum of the positive support function cannot lie in the
interior of the F-unit ball. -/
theorem supportMaximizerUnit {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p y : Vec ι) (hx : OnSphere x)
    (hy : Tangent x y) (hF : F.F x y≤1)
    (hH : 0<support F.F x p)
    (he : dot p y=support F.F x p)
    (hb : BddAbove (supportSet F x p)) :
    F.F x y=1 := by
  have hyn : y≠0 := by
    intro h0
    rw [h0] at he
    have hz : dot p 0=0 := by simp [dot]
    rw [hz] at he
    linarith
  have hpos := F.positive x y hx hy hyn
  by_contra hne
  have hlt : F.F x y<1 := lt_of_le_of_ne hF hne
  let t := (F.F x y)⁻¹
  have ht : 0<t := inv_pos.mpr hpos
  have ht1 : 1<t := by
    by_contra! hh
    have hm : t*F.F x y≤1*F.F x y := mul_le_mul_of_nonneg_right hh hpos.le
    have hprod : t*F.F x y=1 := inv_mul_cancel₀ (ne_of_gt hpos)
    linarith
  have hunit : F.F x (t • y)=1 := by
    rw [F.posHomogeneous x y t hx hy ht]
    exact inv_mul_cancel₀ (ne_of_gt hpos)
  have hle := pairingLeSupport F x p (t • y) hb (tangentScaled x y t hy) hunit.le
  rw [dotSmulRight,he] at hle
  nlinarith [mul_pos (sub_pos.mpr ht1) hH]

/-- Differentiation of the support maximum along one line. For every
actual supporting vector y, H(p+t u)-<p+t u,y> is minimized at zero.
Its derivative therefore vanishes. -/
theorem supportDirectionalDerivativeAtMax {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p u y : Vec ι)
    (hy : Tangent x y) (hF : F.F x y≤1)
    (hb : ∀ q, BddAbove (supportSet F x q))
    (he : support F.F x p=dot p y)
    (d : ℝ)
    (hd : HasDerivAt (fun t : ℝ => support F.F x (p+t • u)) d 0) :
    d=dot u y := by
  have hlinfun : (fun t : ℝ => dot (p+t • u) y) =
      fun t : ℝ => dot p y+t*dot u y := by
    funext t
    rw [dotAddLeft,dotSmulLeft]
  have hlin : HasDerivAt (fun t : ℝ => dot (p+t • u) y) (dot u y) 0 := by
    rw [hlinfun]
    simpa only [one_mul,zero_add] using (hasDerivAt_const (0:ℝ) (dot p y)).add
      ((hasDerivAt_id (0:ℝ)).mul_const (dot u y))
  let f := fun t : ℝ => support F.F x (p+t • u)-dot (p+t • u) y
  have hmin : IsLocalMin f 0 := by
    have h0 : f 0=0 := by simp [f,he]
    refine Filter.Eventually.of_forall (fun t => ?_)
    rw [h0]
    exact sub_nonneg.mpr (pairingLeSupport F x (p+t • u) y (hb _) hy hF)
  have hf : HasDerivAt f (d-dot u y) 0 := hd.sub hlin
  have hzero := hmin.deriv_eq_zero
  rw [hf.deriv] at hzero
  linarith

/-- Actual uniqueness of the tangent Legendre velocity, independent of
existence or of any curvature hypothesis. -/
theorem dualVelocityUnique {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p y z : Vec ι)
    (hy : DualVelocity F x p y) (hz : DualVelocity F x p z) :
    y=z := by
  have hy0 : dot x y=0 := hy.1
  have hz0 : dot x z=0 := hz.1
  have htan : Tangent x (y-z) := by
    change dot x (y-z)=0
    unfold dot at hy0 hz0 ⊢
    simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
    linarith
  have he := (hy.2.2 (y-z) htan).symm.trans (hz.2.2 (y-z) htan)
  have hzero : dot (y-z) (y-z)=0 := by
    unfold dot at he ⊢
    simp only [Pi.sub_apply,sub_mul,mul_sub,Finset.sum_sub_distrib] at he ⊢
    linarith
  exact sub_eq_zero.mp (roundDotSelfZero (y-z) hzero)

end
end HomogeneousRanders
