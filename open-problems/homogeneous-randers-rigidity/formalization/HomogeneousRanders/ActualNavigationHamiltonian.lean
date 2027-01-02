import HomogeneousRanders.ActualNavigationUnitBall
import HomogeneousRanders.ActualNavigationCentralizer
import HomogeneousRanders.ActualMixedHamiltonMomentum
import HomogeneousRanders.ActualGlobalKillingMomentum

/-! The translated-ball identity determines the actual unit
momentum, and differentiation on a tangent-state curve determines
the first variation of the original norm, including base variation. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators
open Filter Topology Set
variable {m : ℕ}

theorem actualNavigationWindTangent (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : Skew A) (x : Vec (Fin m)) : Tangent x (ambientAct A x) := by
  have h := navigationWindSkewPairing A hA x x
  rw [dotComm (ambientAct A x) x] at h
  change dot x (ambientAct A x)=0
  linarith

theorem actualNavigationMomentumDirection
    (F : SphereMetric (Fin m)) (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : Skew A) (hNav : NavigationSupport F.F A)
    (x y : Vec (Fin m)) (hx : OnSphere x) (hy : Tangent x y)
    (hu : F.F x y=1) :
    let p := primalMomentum F x y
    let r := roundLength p
    let w := ambientAct A x
    let n := y-w
    dot n n=1 ∧ Tangent x n ∧ p=r • n ∧ 0<r ∧
      r*(1+dot n w)=1 := by
  let p := primalMomentum F x y
  let r := roundLength p
  let w := ambientAct A x
  let n := y-w
  have hw : Tangent x w := actualNavigationWindTangent A hA x
  have hyn : y≠0 := by intro h; rw [h,F.zero x hx] at hu;norm_num at hu
  obtain ⟨hp,hH,hpy⟩ := actualUnitMomentumLegendre F x y hx hy hu
  have hr : 0<r := roundLengthPositive p (actualUnitMomentumNonzero F x y hx hy hu)
  have hn : dot n n=1 := by
    have h := actualNavigationBoundaryEquation F x w hx hw
      (fun q hq=>hNav x q hx hq) y hy hyn
    rw [hu,one_smul,one_pow] at h
    exact h
  have hnt : Tangent x n := by
    change dot x (y-w)=0
    rw [dotSubRight,show dot x y=0 from hy,show dot x w=0 from hw];ring
  have hH' := hNav x p hx hp
  rw [hH] at hH'
  change 1=r+dot p w at hH'
  have hpn : dot p n=r := by
    change dot p (y-w)=r
    rw [dotSubRight,hpy];linarith
  have hrr : r^2=dot p p := actualRoundLengthSquare p
  have hz : dot (p-r • n) (p-r • n)=0 := by
    rw [dotSubLeft,dotSubRight,dotSubRight,dotSmulRight,dotSmulLeft,
      dotSmulLeft,dotSmulRight,hpn,dotComm n p,hpn,hn,←hrr]
    ring
  have he := sub_eq_zero.mp (roundDotSelfZero _ hz)
  refine ⟨hn,hnt,he,hr,?_⟩
  rw [he,dotSmulLeft] at hH'
  nlinarith

theorem actualNavigationRoundDirectionUnit
    (F : SphereMetric (Fin m)) (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : Skew A) (hNav : NavigationSupport F.F A)
    (x n : Vec (Fin m)) (hx : OnSphere x) (hn : Tangent x n)
    (hunit : dot n n=1) :
    let w := ambientAct A x
    let y := n+w
    Tangent x y ∧ F.F x y=1 ∧
      primalMomentum F x y=(1+dot n w)⁻¹ • n := by
  let w := ambientAct A x
  let y := n+w
  have hw := actualNavigationWindTangent A hA x
  have hy : Tangent x y := by
    change dot x (n+w)=0
    rw [dotAddRight,show dot x n=0 from hn,show dot x w=0 from hw];ring
  have hnz : n≠0 := by intro h;rw [h] at hunit;simp [dot] at hunit
  have hr : roundLength n=1 := by unfold roundLength;rw [hunit];simp
  have hyw : y-w=n := add_sub_cancel_right n w
  have hle : F.F x y≤1 := (actualNavigationUnitBallIff F x w hx hw
    (fun p hp=>hNav x p hx hp) y hy).2 (by rw [hyw,hr])
  have hH := hNav x n hx hn
  rw [hr] at hH
  have hp := supportPositiveAtTangent F x n hx hn hnz
    (supportSetsBounded F x n hx hn hnz n)
  have hpair := primalSupportPairingBound F x n y hx hn hnz hy
  have he : dot n y=1+dot n w := by change dot n (n+w)=_;rw [dotAddRight,hunit]
  rw [he,←hH] at hpair
  have hge : 1≤F.F x y := by
    apply (le_of_mul_le_mul_left ?_ hp)
    simpa using hpair
  have hu := le_antisymm hle hge
  have hs := actualNavigationMomentumDirection F A hA hNav x y hx hy hu
  dsimp only at hs
  change Tangent x y ∧ F.F x y=1 ∧ _
  rw [show ambientAct A x=w from rfl,hyw] at hs
  refine ⟨hy,hu,?_⟩
  rw [hs.2.2.1]
  have hscale : roundLength (primalMomentum F x y)=(1+dot n w)⁻¹ := by
    have hne : 1+dot n w≠0 := by rw [←hH];exact ne_of_gt hp
    rw [←one_div]
    exact (eq_div_iff hne).2 hs.2.2.2.2
  rw [hscale]

/-- The derivative of the actual norm along a moving tangent state.
The identity uses the canonical primal momentum, not a new choice
of ambient extension. -/
theorem actualNavigationNormCurveDerivative
    (F : SphereMetric (Fin m)) (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : Skew A) (hNav : NavigationSupport F.F A)
    (X Y : ℝ→Vec (Fin m)) (t : ℝ) (xd yd : Vec (Fin m))
    (hX : HasDerivAt X xd t) (hY : HasDerivAt Y yd t)
    (hx : OnSphere (X t)) (hy : Tangent (X t) (Y t))
    (hu : F.F (X t) (Y t)=1)
    (hnear : ∀ᶠ s in nhds t, OnSphere (X s) ∧ Tangent (X s) (Y s)) :
    HasDerivAt (fun s=>F.F (X s) (Y s))
      (dot (primalMomentum F (X t) (Y t)) (yd-ambientAct A xd)) t := by
  let a := fun s=>F.F (X s) (Y s)
  let p := primalMomentum F (X t) (Y t)
  let r := roundLength p
  let w := ambientAct A (X t)
  let n := Y t-w
  let W := (navigationWindLinear A).toContinuousLinearMap
  have hyn : Y t≠0 := by intro h;rw [h,F.zero _ hx] at hu;norm_num at hu
  have hF := (F.smoothSlit.contDiffAt
    (slitAmbientOpen.mem_nhds (tangentSlitMember _ _ hx hy hyn))).differentiableAt (by simp)
  have had : DifferentiableAt ℝ a t := hF.comp (g := Function.uncurry F.F) (f := fun s => (X s,Y s)) t (hX.differentiableAt.prodMk hY.differentiableAt)
  let da := deriv a t
  have ha : HasDerivAt a da t := had.hasDerivAt
  have ha1 : a t=1 := hu
  have hW : HasDerivAt (fun s=>ambientAct A (X s)) (ambientAct A xd) t :=
    W.hasFDerivAt.comp_hasDerivAt t hX
  let Z := fun s=>Y s-a s • ambientAct A (X s)
  have hz : Z t=n := by dsimp [Z,n,w];rw [ha1,one_smul]
  have hZd : HasDerivAt Z (yd-(da • w+ambientAct A xd)) t := by
    have h := hY.sub (ha.smul hW)
    simpa [Z,w,ha1,one_smul,add_comm] using h
  have hdot := dotCurveDerivativeActual Z Z t _ _ hZd hZd
  have hnearY : ∀ᶠ s in nhds t,Y s≠0 :=
    hY.continuousAt.eventually (isOpen_ne.mem_nhds hyn)
  have he : (fun s=>dot (Z s) (Z s))=ᶠ[nhds t](fun s=>a s^2) := by
    filter_upwards [hnear,hnearY] with s hs hsY
    exact actualNavigationBoundaryEquation F (X s) (ambientAct A (X s))
      hs.1 (actualNavigationWindTangent A hA (X s))
      (fun q hq=>hNav (X s) q hs.1 hq) (Y s) hs.2 hsY
  have hEq := hdot.unique ((ha.pow 2).congr_of_eventuallyEq he)
  have hs := actualNavigationMomentumDirection F A hA hNav (X t) (Y t) hx hy hu
  change dot n n=1 ∧ Tangent (X t) n ∧ p=r • n ∧ 0<r ∧ r*(1+dot n w)=1 at hs
  rw [hz,dotComm (yd-(da • w+ambientAct A xd)) n,dotSubRight,dotAddRight,
    dotSmulRight,ha1] at hEq
  have hda : dot n (yd-ambientAct A xd)=da*(1+dot n w) := by
    rw [dotSubRight];norm_num at hEq;linarith
  have hprod : r*dot n (yd-ambientAct A xd)=da := by
    rw [hda,mul_left_comm,hs.2.2.2.2,mul_one]
  convert ha using 1
  change dot p (yd-ambientAct A xd)=da
  rw [hs.2.2.1,dotSmulLeft,hprod]

end
end HomogeneousRanders
