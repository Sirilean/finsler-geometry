import HomogeneousRanders.RadialGradient

/-!
# Actual Legendre energy conjugacy on the tangent fibre

The maximization over every positive ray is replaced by its exact
quadratic upper bound; the bound is achieved at the genuine support
maximizer scaled by H(p). This avoids an artificial dual-energy axiom.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section

theorem supportHomogeneousPositive {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p : Vec ι) (a : ℝ)
    (ha : 0<a) (hx : OnSphere x) (hp : Tangent x p) (hpn : p≠0) :
    support F.F x (a • p)=a*support F.F x p := by
  obtain ⟨y,hy,hy1,hym⟩ := actualSupportMax F x p hx hp hpn
  have hap := tangentScaled x p a hp
  have hane : a • p≠0 := smul_ne_zero (ne_of_gt ha) hpn
  obtain ⟨z,hz,hz1,hzm⟩ := actualSupportMax F x (a • p) hx hap hane
  have hbd := supportSetsBounded F x p hx hp hpn
  have hyb := pairingLeSupport F x (a • p) y (hbd _) hy hy1.le
  have hzb := pairingLeSupport F x p z (hbd _) hz hz1.le
  rw [dotSmulLeft,hym] at hyb
  rw [dotSmulLeft] at hzm
  have h := mul_le_mul_of_nonneg_left hzb ha.le
  linarith

theorem primalSupportPairingBound {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p z : Vec ι)
    (hx : OnSphere x) (hp : Tangent x p) (hpn : p≠0)
    (hz : Tangent x z) :
    dot p z≤support F.F x p*F.F x z := by
  by_cases hzero : z=0
  · subst z
    simp [dot,F.zero x hx]
  · have hF := F.positive x z hx hz hzero
    let w := (F.F x z)⁻¹ • z
    have hw : Tangent x w := tangentScaled x z _ hz
    have hwF : F.F x w=1 := by
      unfold w
      rw [F.posHomogeneous x z _ hx hz (inv_pos.mpr hF),inv_mul_cancel₀ (ne_of_gt hF)]
    have hb := pairingLeSupport F x p w (supportSetsBounded F x p hx hp hpn p) hw hwF.le
    change dot p ((F.F x z)⁻¹ • z)≤_ at hb
    rw [dotSmulRight,←div_eq_inv_mul] at hb
    exact (div_le_iff₀ hF).mp hb

/-- The maximum of the actual primal energy pairing is H(p)^2/2. -/
theorem energyConjugateActual {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p : Vec ι)
    (hx : OnSphere x) (hp : Tangent x p) (hpn : p≠0) :
    ∃ z, Tangent x z ∧ dot p z-energy F.F x z=(support F.F x p)^2/2 ∧
      ∀ w, Tangent x w → dot p w-energy F.F x w≤(support F.F x p)^2/2 := by
  obtain ⟨y,hy,hy1,hym⟩ := actualSupportMax F x p hx hp hpn
  let H := support F.F x p
  have hH : 0<H := supportPositiveAtTangent F x p hx hp hpn
    (supportSetsBounded F x p hx hp hpn p)
  let z := H • y
  refine ⟨z,tangentScaled x y H hy,?_,?_⟩
  · change dot p (H • y)-energy F.F x (H • y)=H^2/2
    rw [dotSmulRight,energyNonnegativeScale F x y hx hy H hH.le]
    rw [hym]
    change H*H-H^2*energy F.F x y=H^2/2
    unfold energy
    rw [hy1]
    ring
  · intro w hw
    have he := primalSupportPairingBound F x p w hx hp hpn hw
    change dot p w≤H*F.F x w at he
    unfold energy
    change dot p w-(F.F x w)^2/2≤H^2/2
    nlinarith [sq_nonneg (F.F x w-H)]

/-- At the actual Legendre maximum, the derivative of the primal
energy paired with any tangent direction is the given covector.
Stationarity is taken along the actual unconstrained affine line in
the tangent space, not an assumed Euler relation. -/
theorem energyLegendreStationarity {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p z : Vec ι)
    (hx : OnSphere x) (hz : Tangent x z) (hzn : z≠0)
    (hm : ∀ w, Tangent x w →
      dot p w-energy F.F x w≤dot p z-energy F.F x z) :
    ∀ u, Tangent x u → fderiv ℝ (energy F.F x) z u=dot p u := by
  intro u hu
  let g := fun t : ℝ => dot p (z+t • u)-energy F.F x (z+t • u)
  have he := (fibreEnergyContDiffAt F x z hx hz hzn).differentiableAt (by simp)
  have hline := affineHasDerivAt z u 0
  have hE : HasDerivAt (fun t : ℝ => energy F.F x (z+t • u))
      (fderiv ℝ (energy F.F x) z u) 0 := by
    have he0 : HasFDerivAt (energy F.F x) (fderiv ℝ (energy F.F x) z) (z+(0:ℝ) • u) := by simpa using he.hasFDerivAt
    exact he0.comp_hasDerivAt 0 hline
  have hl := (dotCLM p).hasFDerivAt.comp_hasDerivAt 0 hline
  have hL : HasDerivAt (fun t : ℝ => dot p (z+t • u)) (dot p u) 0 := by
    simpa only [Function.comp_def,dotCLM_apply,dotSwapActual] using hl
  have hd : HasDerivAt g (dot p u-fderiv ℝ (energy F.F x) z u) 0 := hL.sub hE
  have hloc : IsLocalMax g 0 := by
    apply Filter.Eventually.of_forall
    intro t
    have ht : Tangent x (z+t • u) := by
      change dot x (z+t • u)=0
      rw [dotAddRight,dotSmulRight,show dot x z=0 from hz,show dot x u=0 from hu]
      ring
    simpa [g] using hm (z+t • u) ht
  have h0 := hloc.deriv_eq_zero
  rw [hd.deriv] at h0
  linarith

/-- For the unit support maximum y with dot(p,y)=H, apply the
previous stationarity to H*y, obtaining the Legendre energy gradient
at the actual optimum. -/
theorem actualEnergyLegendre {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x p : Vec ι)
    (hx : OnSphere x) (hp : Tangent x p) (hpn : p≠0) :
    ∃ z, Tangent x z ∧ z≠0 ∧ F.F x z=support F.F x p ∧
      ∀ u, Tangent x u → fderiv ℝ (energy F.F x) z u=dot p u := by
  obtain ⟨y,hy,hy1,hym⟩ := actualSupportMax F x p hx hp hpn
  let H := support F.F x p
  have hH : 0<H := supportPositiveAtTangent F x p hx hp hpn
    (supportSetsBounded F x p hx hp hpn p)
  have hyn : y≠0 := by
    intro h
    rw [h,F.zero x hx] at hy1
    norm_num at hy1
  have hz : Tangent x (H • y) := tangentScaled x y H hy
  have hzn := smul_ne_zero (ne_of_gt hH) hyn
  have hF : F.F x (H • y)=H := by rw [F.posHomogeneous x y H hx hy hH,hy1,mul_one]
  refine ⟨H • y,hz,hzn,hF,energyLegendreStationarity F x p _ hx hz hzn ?_⟩
  intro w hw
  have hbound := primalSupportPairingBound F x p w hx hp hpn hw
  have heq : dot p (H • y)-energy F.F x (H • y)=H^2/2 := by
    rw [dotSmulRight,hym]
    unfold energy
    rw [hF]
    ring
  rw [heq]
  change dot p w≤H*F.F x w at hbound
  unfold energy
  nlinarith [sq_nonneg (F.F x w-H)]

end
end HomogeneousRanders
