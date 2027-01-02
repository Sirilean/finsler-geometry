import HomogeneousRanders.CompactIndicatrix
import HomogeneousRanders.IntermediateGoals

/-!
# The compact unit ball and stationarity of actual Legendre maximizers

The stationarity proof differentiates a normalized tangent variation.
In particular the linear Legendre condition is deduced from a maximum
of the actual support function, rather than supplied as a new premise
of Randers rigidity.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped BigOperators

theorem fUnitBallClosed {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p : Vec ι) (hx : OnSphere x)
    (hp : Tangent x p) (hpn : p≠0) :
    IsClosed (fUnitBall F x) := by
  let T := tangentSpace x
  let S : Set T := {z | F.F x z.val≤1}
  have hc : Continuous (fun z : T => F.F x z.val) :=
    continuousOn_iff_continuous_restrict.mp (continuousOnTangent F x p hx hp hpn)
  have hS : IsClosed S := isClosed_le hc continuous_const
  have hT : IsClosed T := tangentSpaceClosed x
  have hclosed : IsClosed ((Subtype.val : T → Vec ι) '' S) :=
    hT.isClosedMap_subtype_val S hS
  have heq : ((Subtype.val : T → Vec ι) '' S)=fUnitBall F x := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.property,hz⟩
    · intro hy
      exact ⟨⟨y,hy.1⟩,hy.2,rfl⟩
  rwa [heq] at hclosed

theorem fUnitBallCompact {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p : Vec ι) (hx : OnSphere x)
    (hp : Tangent x p) (hpn : p≠0) :
    IsCompact (fUnitBall F x) := by
  obtain ⟨c,hc,hmin⟩ := positiveLowerFromCompact F x hx
    (roundTangentSphereCompact x) (roundTangentSphereNonempty x p hp hpn)
    (continuousOnRoundTangentSphere F x hx)
  let box : Set (Vec ι) := Set.pi Set.univ (fun _ => Set.Icc (-(1/c)) (1/c))
  have hbox : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  apply hbox.of_isClosed_subset (fUnitBallClosed F x p hx hp hpn)
  intro y hy i hi
  have hr : roundLength y≤1/c := (le_div_iff₀ hc).2
    (by linarith [tangentLowerBound F x y hx hy.1 c hmin,hy.2])
  exact abs_le.mp ((componentAbsLeRoundLength y i).trans hr)

/-- Actual unit-ball support maximum, with no extra compactness premise. -/
theorem actualSupportMax {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p : Vec ι) (hx : OnSphere x)
    (hp : Tangent x p) (hpn : p≠0) :
    ∃ y, Tangent x y ∧ F.F x y=1 ∧ dot p y=support F.F x p := by
  have hb := supportSetsBounded F x p hx hp hpn p
  have hpos := supportPositiveAtTangent F x p hx hp hpn hb
  obtain ⟨y,hy,he⟩ := supportMaxAttainedFromCompact F x p hx
    (fUnitBallCompact F x p hx hp hpn) hb
  exact ⟨y,hy.1,supportMaximizerUnit F x p y hx hy.1 hy.2 hpos he hb,he⟩

/-- The normalized variation g(t)=<p,y+t z>/F(y+t z)
has a local maximum at zero. Its derivative gives the actual
first Legendre relation once the derivative of the primal norm is
identified. -/
theorem supportMaximumStationarity {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p y z : Vec ι)
    (hx : OnSphere x) (hy : Tangent x y) (hz : Tangent x z)
    (hunit : F.F x y=1)
    (hmax : dot p y=support F.F x p)
    (hb : BddAbove (supportSet F x p))
    (d : ℝ) (hd : HasDerivAt (fun t : ℝ => F.F x (y+t • z)) d 0) :
    dot p z=support F.F x p*d := by
  let f := fun t : ℝ => F.F x (y+t • z)
  have hf0 : f 0=1 := by simpa [f] using hunit
  have hfpos : ∀ᶠ t in nhds (0:ℝ), 0<f t := by
    have h0 : 0<f 0 := by rw [hf0]; norm_num
    exact hd.continuousAt.eventually (lt_mem_nhds h0)
  let a := fun t : ℝ => dot p (y+t • z)
  have haeq : a = fun t : ℝ => dot p y+t*dot p z := by
    funext t
    simp only [a,dotAddRight,dotSmulRight]
  have ha : HasDerivAt a (dot p z) 0 := by
    rw [haeq]
    simpa only [one_mul,zero_add] using (hasDerivAt_const (0:ℝ) (dot p y)).add
      ((hasDerivAt_id (0:ℝ)).mul_const (dot p z))
  let g := fun t => a t/f t
  have hg : HasDerivAt g (dot p z-dot p y*d) 0 := by
    have h := ha.div (show HasDerivAt f d 0 from hd) (by rw [hf0]; norm_num)
    have ha0 : a 0=dot p y := by simp [a]
    simpa [g,hf0,ha0] using h
  have hg0 : g 0=support F.F x p := by simp [g,a,hf0,hmax]
  have hloc : IsLocalMax g 0 := by
    filter_upwards [hfpos] with t ht
    let u := y+t • z
    have hut : Tangent x u := by
      change dot x (y+t • z)=0
      rw [dotAddRight,dotSmulRight,show dot x y=0 from hy,show dot x z=0 from hz]
      ring
    let w := (f t)⁻¹ • u
    have hwt : Tangent x w := tangentScaled x u _ hut
    have hw : F.F x w=1 := by
      unfold w
      rw [F.posHomogeneous x u (f t)⁻¹ hx hut (inv_pos.mpr ht)]
      exact inv_mul_cancel₀ (ne_of_gt ht)
    have he := pairingLeSupport F x p w hb hwt hw.le
    change dot p ((f t)⁻¹ • u)≤support F.F x p at he
    rw [dotSmulRight] at he
    rw [hg0]
    change a t/f t≤support F.F x p
    simpa [a,u,div_eq_mul_inv,mul_comm] using he
  have hzero := hloc.deriv_eq_zero
  rw [hg.deriv] at hzero
  rw [← hmax]
  linarith

/-- Pairing of the first derivative of the actual support function
with each tangent direction agrees with its actual maximizing vector. -/
theorem supportDifferentialAtActualMax {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p y : Vec ι)
    (hx : OnSphere x) (hp : Tangent x p) (hpn : p≠0)
    (hy : Tangent x y) (hF : F.F x y≤1)
    (he : dot p y=support F.F x p)
    (hdiff : DifferentiableAt ℝ (support F.F x) p) :
    ∀ u, fderiv ℝ (support F.F x) p u=dot u y := by
  intro u
  have hl : HasDerivAt (fun t : ℝ => p+t • u) u 0 := by
    simpa only [one_smul,zero_add] using (hasDerivAt_const (0:ℝ) p).add ((hasDerivAt_id (0:ℝ)).smul_const u)
  have hbase : HasFDerivAt (support F.F x) (fderiv ℝ (support F.F x) p) (p+(0:ℝ) • u) := by simpa using hdiff.hasFDerivAt
  have hd := hbase.comp_hasDerivAt 0 hl
  have hd' : HasDerivAt (fun t : ℝ => support F.F x (p+t • u))
      (fderiv ℝ (support F.F x) p u) 0 := by simpa using hd
  exact supportDirectionalDerivativeAtMax F x p u y hy hF
    (supportSetsBounded F x p hx hp hpn) he.symm _ hd'

/-- Legendre velocity existence and uniqueness follows from actual
support differentiability, with no assumed maximizing vector. -/
theorem dualVelocityAtDifferentiableSupport {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p : Vec ι) (hx : OnSphere x)
    (hp : Tangent x p) (hpn : p≠0)
    (hdiff : DifferentiableAt ℝ (support F.F x) p) :
    ∃! y, DualVelocity F x p y := by
  obtain ⟨y,hy,hunit,hmax⟩ := actualSupportMax F x p hx hp hpn
  have hvel : DualVelocity F x p y :=
    ⟨hy,hunit,fun u _ => (supportDifferentialAtActualMax F x p y hx hp hpn hy hunit.le hmax hdiff u).trans (dotComm u y)⟩
  exact ⟨y,hvel,fun z hz => dualVelocityUnique F x p z y hz hvel⟩

/-- Strong convexity must imply strict convexity on the full tangent
fibre, including a segment through zero. This is still an open
analytic bridge using the actual energy and regularity. -/
def StrictConvexEnergyGoal : Prop :=
  ∀ n : ℕ, 1<n → ∀ F : SphereMetric (Fin (n+1)),
    ∀ x, OnSphere x →
      StrictConvexOn ℝ (tangentSpace x) (energy F.F x)

/-- The convex support differentiability bridge remains open; the
preceding actual theorem then supplies DualVelocityGoal. -/
def SupportDifferentiableGoal : Prop :=
  ∀ n : ℕ, 1<n → ∀ F : SphereMetric (Fin (n+1)),
    ∀ x p, OnSphere x → Tangent x p → p≠0 →
      DifferentiableAt ℝ (support F.F x) p

/-- If the actual support differentiability theorem is supplied, the
remaining pieces of the dual velocity existence goal are now deduced
from compactness, actual support maxima and the uniqueness argument. -/
theorem dualVelocityGoalFromDifferentiability
    (h : SupportDifferentiableGoal) : DualVelocityGoal := by
  intro n hn F x p hx hp hpn
  exact ⟨supportPositiveAtTangent F x p hx hp hpn
       (supportSetsBounded F x p hx hp hpn p),
       dualVelocityAtDifferentiableSupport F x p hx hp hpn (h n hn F x p hx hp hpn)⟩

end
end HomogeneousRanders
