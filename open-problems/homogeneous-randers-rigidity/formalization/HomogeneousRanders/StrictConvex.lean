import HomogeneousRanders.LegendreLink
import HomogeneousRanders.CalculusBridge

/-!
# Strong Hessian to strict convexity on a tangent fibre

The nonzero-segment case uses the ordinary mean-value theorem twice
and compares the two difference quotients. Segments through zero are
handled separately by positive degree-two homogeneity, so no illegal
second derivative at the zero section is invoked.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

/-- Exact strict chord inequality for a twice differentiable scalar
function of strictly positive second derivative on [0,1]. -/
theorem strictChordOfPositiveSecond
    (f f' f'' : ℝ → ℝ) (t : ℝ) (ht : 0<t) (ht1 : t<1)
    (h1 : ∀ s∈Set.Icc (0:ℝ) 1, HasDerivAt f (f' s) s)
    (h2 : ∀ s∈Set.Icc (0:ℝ) 1, HasDerivAt f' (f'' s) s)
    (hpos : ∀ s∈Set.Ioo (0:ℝ) 1, 0<f'' s) :
    f t < (1-t)*f 0+t*f 1 := by
  have segCont : ∀ a b : ℝ, 0≤a → b≤1 →
      ContinuousOn f (Set.Icc a b) := by
    intro a b ha hb s hs
    exact (h1 s ⟨ha.trans hs.1,hs.2.trans hb⟩).continuousAt.continuousWithinAt
  have segDiff : ∀ a b : ℝ, 0≤a → b≤1 →
      DifferentiableOn ℝ f (Set.Ioo a b) := by
    intro a b ha hb s hs
    exact (h1 s ⟨ha.trans hs.1.le,hs.2.le.trans hb⟩).differentiableAt.differentiableWithinAt
  obtain ⟨u,hu,hdu⟩ := exists_deriv_eq_slope f ht
    (segCont 0 t le_rfl ht1.le) (segDiff 0 t le_rfl ht1.le)
  obtain ⟨v,hv,hdv⟩ := exists_deriv_eq_slope f ht1
    (segCont t 1 ht.le le_rfl) (segDiff t 1 ht.le le_rfl)
  have hu01 : u∈Set.Ioo (0:ℝ) 1 := ⟨hu.1,hu.2.trans ht1⟩
  have hv01 : v∈Set.Ioo (0:ℝ) 1 := ⟨ht.trans hv.1,hv.2⟩
  have huv : u<v := hu.2.trans hv.1
  have hcont' : ContinuousOn f' (Set.Icc u v) := by
    intro s hs
    exact (h2 s ⟨hu01.1.le.trans hs.1,hs.2.trans hv01.2.le⟩).continuousAt.continuousWithinAt
  have hdiff' : DifferentiableOn ℝ f' (Set.Ioo u v) := by
    intro s hs
    exact (h2 s ⟨hu01.1.le.trans hs.1.le,hs.2.le.trans hv01.2.le⟩).differentiableAt.differentiableWithinAt
  obtain ⟨w,hw,hdw⟩ := exists_deriv_eq_slope f' huv hcont' hdiff'
  have hw01 : w∈Set.Ioo (0:ℝ) 1 := ⟨hu01.1.trans hw.1,hw.2.trans hv01.2⟩
  rw [(h1 u ⟨hu01.1.le,hu01.2.le⟩).deriv,sub_zero] at hdu
  rw [(h1 v ⟨hv01.1.le,hv01.2.le⟩).deriv] at hdv
  rw [(h2 w ⟨hw01.1.le,hw01.2.le⟩).deriv] at hdw
  have hmon : f' u<f' v := by
    have hp : 0<(f' v-f' u)/(v-u) := by rw [← hdw]; exact hpos w hw01
    have hs : 0<f' v-f' u := (div_pos_iff_of_pos_right (sub_pos.mpr huv)).mp hp
    linarith
  rw [hdu,hdv] at hmon
  have hm := (div_lt_div_iff₀ ht (sub_pos.mpr ht1)).mp hmon
  nlinarith

/-- Algebraic gap when the segment crosses zero at s and t lies
on or to the right of s. -/
theorem zeroCrossRightGap (s t : ℝ)
    (hs : 0≤s) (hst : s≤t) (ht : 0<t) (ht1 : t<1) :
    (t-s)^2<t*(1-s)^2 := by
  have hdiff : 0<t-s^2 := by
    by_cases h0 : s=0
    · rw [h0]; nlinarith
    · have hs0 : 0<s := lt_of_le_of_ne hs (Ne.symm h0)
      have hs1 : s<1 := hst.trans_lt ht1
      have hprod : 0<s*(1-s) := mul_pos hs0 (by linarith)
      nlinarith
  have hp := mul_pos (sub_pos.mpr ht1) hdiff
  nlinarith

/-- Left-hand counterpart, obtained by reversing the parameter. -/
theorem zeroCrossLeftGap (s t : ℝ)
    (hs : s≤1) (hts : t≤s) (ht : 0<t) (ht1 : t<1) :
    (s-t)^2<(1-t)*s^2 := by
  have h := zeroCrossRightGap (1-s) (1-t)
    (by linarith) (by linarith) (by linarith) (by linarith)
  convert h using 1 <;> ring

/-- A piecewise quadratic with positive coefficients on either side of its
common zero lies strictly below its endpoint chord. -/
theorem strictChordAcrossZero (a b s t : ℝ)
    (ha : 0<a) (hb : 0<b) (hs : 0≤s) (hs1 : s≤1)
    (ht : 0<t) (ht1 : t<1)
    (g0 : ℝ) (hgt : g0=if t≤s then a*(s-t)^2 else b*(t-s)^2) :
    g0 < (1-t)*(a*s^2)+t*(b*(1-s)^2) := by
  by_cases hts : t≤s
  · rw [hgt,if_pos hts]
    have hgap := mul_lt_mul_of_pos_left (zeroCrossLeftGap s t hs1 hts ht ht1) ha
    have hnonneg : 0≤t*(b*(1-s)^2) := mul_nonneg ht.le (mul_nonneg hb.le (sq_nonneg _))
    nlinarith
  · rw [hgt,if_neg hts]
    have hgap := mul_lt_mul_of_pos_left
      (zeroCrossRightGap s t hs (le_of_not_ge hts) ht ht1) hb
    have hnonneg : 0≤(1-t)*(a*s^2) := mul_nonneg (by linarith) (mul_nonneg ha.le (sq_nonneg _))
    nlinarith

/-- The energy has exactly positive degree-two homogeneity on the
actual tangent fibre, including scale zero (by the norm zero axiom). -/
theorem energyNonnegativeScale {ι : Type*} [Fintype ι] (F : SphereMetric ι)
    (x y : Vec ι) (hx : OnSphere x) (hy : Tangent x y) (s : ℝ) (hs : 0≤s) :
    energy F.F x (s • y)=s^2*energy F.F x y := by
  rcases eq_or_lt_of_le hs with hz | hz
  · subst s
    simp [energy,F.zero x hx]
  · unfold energy
    rw [F.posHomogeneous x y s hx hy hz]
    ring

/-- Actual fibre energy evaluated on the two sides of a zero-crossing
affine segment, using only the raw metric's homogeneity. -/
theorem fibreEnergyAcrossZero {ι : Type*} [Fintype ι] (F : SphereMetric ι)
    (x y d : Vec ι) (hx : OnSphere x) (hd : Tangent x d)
    (s t : ℝ) (hzero : y+s • d=0) :
    energy F.F x (y+t • d)=
      if t≤s then energy F.F x (-d)*(s-t)^2
        else energy F.F x d*(t-s)^2 := by
  have hy : y=-(s • d) := eq_neg_of_add_eq_zero_left hzero
  by_cases hts : t≤s
  · rw [if_pos hts,hy]
    have hv : -(s • d)+t • d=(s-t) • (-d) := by
      rw [sub_smul,smul_neg,smul_neg]
      abel
    rw [hv,energyNonnegativeScale F x (-d) hx
      (by unfold Tangent at hd ⊢; simp only [dot,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib] at *; linarith)
      (s-t) (sub_nonneg.mpr hts)]
    ring
  · rw [if_neg hts,hy]
    have hv : -(s • d)+t • d=(t-s) • d := by rw [sub_smul]; abel
    rw [hv,energyNonnegativeScale F x d hx hd (t-s) (sub_nonneg.mpr (le_of_not_ge hts))]
    ring

/-- Differentiate the actual affine-line fibre energy using the
ambient smooth extension and the two Frechet derivatives.
The analytic chain-rule implementation is the remaining local step. -/
def LineEnergyDerivativesGoal : Prop :=
  ∀ n : ℕ, 1<n → ∀ F : SphereMetric (Fin (n+1)),
    ∀ x y d, OnSphere x → Tangent x y → Tangent x d →
    ∀ t : ℝ, y+t • d≠0 →
      HasDerivAt (fun s => energy F.F x (y+s • d))
        ((fderiv ℝ (energy F.F x) (y+t • d)) d) t ∧
      HasDerivAt (fun s => (fderiv ℝ (energy F.F x) (y+s • d)) d)
        (fibreHessian F.F x (y+t • d) d d) t

/-- The entire nonzero affine segment case follows from the explicit
chain rule and the actual positive Hessian of the metric. -/
theorem fibreEnergyNonzeroChord
    (hbridge : LineEnergyDerivativesGoal)
    (n : ℕ) (hn : 1<n) (F : SphereMetric (Fin (n+1)))
    (x y d : Vec (Fin (n+1))) (hx : OnSphere x)
    (hy : Tangent x y) (hd : Tangent x d) (hdn : d≠0)
    (hzero : ∀ s∈Set.Icc (0:ℝ) 1, y+s • d≠0)
    (t : ℝ) (ht : 0<t) (ht1 : t<1) :
    energy F.F x (y+t • d) <
      (1-t)*energy F.F x y+t*energy F.F x (y+d) := by
  let f := fun s : ℝ => energy F.F x (y+s • d)
  let f' := fun s : ℝ => (fderiv ℝ (energy F.F x) (y+s • d)) d
  let f'' := fun s : ℝ => fibreHessian F.F x (y+s • d) d d
  have h1 : ∀ s∈Set.Icc (0:ℝ) 1, HasDerivAt f (f' s) s := by
    intro s hs
    exact (hbridge n hn F x y d hx hy hd s (hzero s hs)).1
  have h2 : ∀ s∈Set.Icc (0:ℝ) 1, HasDerivAt f' (f'' s) s := by
    intro s hs
    exact (hbridge n hn F x y d hx hy hd s (hzero s hs)).2
  have hpos : ∀ s∈Set.Ioo (0:ℝ) 1, 0<f'' s := by
    intro s hs
    have htan : Tangent x (y+s • d) := by
      change dot x (y+s • d)=0
      rw [dotAddRight,dotSmulRight,show dot x y=0 from hy,show dot x d=0 from hd]
      ring
    exact F.strongConvex x (y+s • d) d hx htan
      (hzero s ⟨hs.1.le,hs.2.le⟩) hd hdn
  simpa [f] using strictChordOfPositiveSecond f f' f'' t ht ht1 h1 h2 hpos

/-- Strong convexity along every actual finite segment, pending only
the chain-rule identity LineEnergyDerivativesGoal. -/
theorem strictConvexEnergyFromLineDerivatives
    (hbridge : LineEnergyDerivativesGoal) : StrictConvexEnergyGoal := by
  intro n hn F x hx
  constructor
  · intro y hy z hz a b ha hb hab
    change dot x (a • y+b • z)=0
    rw [dotAddRight,dotSmulRight,dotSmulRight,show dot x y=0 from hy,show dot x z=0 from hz]
    ring
  · intro y hy z hz hne a b ha hb hab
    let d := z-y
    have hd : Tangent x d := by
      unfold Tangent d
      simp only [dot,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
      have h1 : dot x y=0 := hy
      have h2 : dot x z=0 := hz
      unfold dot at h1 h2
      linarith
    have hdn : d≠0 := by
      intro he
      exact hne (sub_eq_zero.mp he).symm
    have hb1 : b<1 := by linarith
    have hsum : a • y+b • z=y+b • d := by
      calc
        _=(a+b) • y+b • (z-y) := by rw [add_smul,smul_sub]; abel
        _=_ := by rw [hab,one_smul]
    have hend : y+d=z := by unfold d; abel
    change energy F.F x (a • y+b • z) < a*energy F.F x y+b*energy F.F x z
    rw [hsum]
    have ha' : a=1-b := by linarith
    rw [ha',← hend]
    by_cases hz0 : ∃ s∈Set.Icc (0:ℝ) 1, y+s • d=0
    · obtain ⟨s,hs,hzero⟩ := hz0
      have hneg : Tangent x (-d) := by
        change dot x (-d)=0
        have ht : dot x d=0 := hd
        simp only [dot,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib] at *
        linarith
      have hdn' : -d≠0 := neg_ne_zero.mpr hdn
      have haE : 0<energy F.F x (-d) := by
        unfold energy
        have hpos := F.positive x (-d) hx hneg hdn'
        positivity
      have hbE : 0<energy F.F x d := by
        unfold energy
        have hpos := F.positive x d hx hd hdn
        positivity
      have hE0 := fibreEnergyAcrossZero F x y d hx hd s 0 hzero
      simp only [zero_smul,add_zero,sub_zero,if_pos hs.1] at hE0
      have hE1 := fibreEnergyAcrossZero F x y d hx hd s 1 hzero
      have hE1' : energy F.F x (y+d)=energy F.F x d*(1-s)^2 := by
        rw [one_smul] at hE1
        by_cases he : s=1
        · rw [he] at hE1 ⊢
          simpa using hE1
        · rw [if_neg (not_le.mpr (lt_of_le_of_ne hs.2 he))] at hE1
          exact hE1
      have hEt := fibreEnergyAcrossZero F x y d hx hd s b hzero
      rw [hE0,hE1']
      exact strictChordAcrossZero _ _ s b haE hbE hs.1 hs.2 hb hb1 _ hEt
    · have hnonzero : ∀ s∈Set.Icc (0:ℝ) 1, y+s • d≠0 := by
        intro s hs he
        exact hz0 ⟨s,hs,he⟩
      exact fibreEnergyNonzeroChord hbridge n hn F x y d hx hy hd hdn hnonzero b hb hb1

/-- Strict convexity forces uniqueness of the actual support maximum:
the midpoint of distinct maximizers would be in the interior but share
the positive maximal pairing. -/
theorem supportMaxUniqueFromStrictConvex
    (hstrict : StrictConvexEnergyGoal)
    (n : ℕ) (hn : 1<n) (F : SphereMetric (Fin (n+1)))
    (x p y z : Vec (Fin (n+1))) (hx : OnSphere x)
    (hp : Tangent x p) (hpn : p≠0)
    (hy : Tangent x y) (hz : Tangent x z)
    (hy1 : F.F x y=1) (hz1 : F.F x z=1)
    (hym : dot p y=support F.F x p)
    (hzm : dot p z=support F.F x p) : y=z := by
  by_contra hne
  let w:= (1/2:ℝ) • y+(1/2:ℝ) • z
  have hw : Tangent x w := by
    change dot x ((1/2:ℝ) • y+(1/2:ℝ) • z)=0
    rw [dotAddRight,dotSmulRight,dotSmulRight,show dot x y=0 from hy,show dot x z=0 from hz]
    ring
  have hsc := (hstrict n hn F x hx).2 hy hz hne
    (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)<1/2 by norm_num)
    (show (1/2:ℝ)+1/2=1 by norm_num)
  change energy F.F x w < (1/2:ℝ)*energy F.F x y+(1/2:ℝ)*energy F.F x z at hsc
  unfold energy at hsc
  rw [hy1,hz1] at hsc
  have hlt : F.F x w<1 := by
    by_contra! h
    have hpos : 0≤F.F x w := normNonnegOnTangent F x w hx hw
    have hp2 : 0≤(F.F x w-1)*(F.F x w+1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hm : dot p w=support F.F x p := by
    change dot p ((1/2:ℝ) • y+(1/2:ℝ) • z)=_
    rw [dotAddRight,dotSmulRight,dotSmulRight,hym,hzm]
    ring
  have hb := supportSetsBounded F x p hx hp hpn p
  have hpos := supportPositiveAtTangent F x p hx hp hpn hb
  have hunit := supportMaximizerUnit F x p w hx hw hlt.le hpos hm hb
  linarith

end
end HomogeneousRanders
