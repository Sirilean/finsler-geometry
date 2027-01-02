import HomogeneousRanders.IntrinsicLegendreInverse

/-!
# Injectivity of the intrinsic Legendre gradient away from zero

The proof compares the derivative along the segment joining two
nonzero tangent vectors. If the segment avoids zero, positivity of
the actual fibre Hessian gives strictly increasing slopes by MVT.
If it crosses zero, Euler homogeneity on the two rays gives opposite
nonzero directional pairings. No reversibility assumption is used.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff

theorem affineEnergyDerivativeGeneral {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x y d : Vec ι)
    (hx : OnSphere x) (hy : Tangent x y) (hd : Tangent x d)
    (t : ℝ) (hne : y+t • d≠0) :
    HasDerivAt (fun s => (fderiv ℝ (energy F.F x) (y+s • d)) d)
      (fibreHessian F.F x (y+t • d) d d) t := by
  have htan := tangentAffine x y d hy hd t
  have h := (fibreEnergyContDiffAt F x (y+t • d) hx htan hne).fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)
  have hclm := h.hasFDerivAt.comp_hasDerivAt t (affineHasDerivAt y d t)
  simpa [fibreHessian,Function.comp_def] using hclm.clm_apply (hasDerivAt_const t d)

theorem gradientPairingStrictMonotonic {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x y z : Vec ι)
    (hx : OnSphere x) (hy : Tangent x y) (hz : Tangent x z)
    (hyn : y≠0) (hzn : z≠0) (hne : y≠z) :
    fderiv ℝ (energy F.F x) y (z-y) <
      fderiv ℝ (energy F.F x) z (z-y) := by
  let d := z-y
  have hd : Tangent x d := by
    change dot x (z-y)=0
    rw [dotSubRight,show dot x z=0 from hz,show dot x y=0 from hy,sub_zero]
  have hdn : d≠0 := sub_ne_zero.mpr hne.symm
  have hend : y+d=z := by unfold d; abel
  by_cases hcross : ∃ t∈Set.Icc (0:ℝ) 1, y+t • d=0
  · obtain ⟨s,hs,hzero⟩ := hcross
    have hs0 : 0<s := by
      rcases eq_or_lt_of_le hs.1 with h|h
      · rw [←h,zero_smul,add_zero] at hzero
        exact False.elim (hyn hzero)
      · exact h
    have hs1 : s<1 := by
      rcases eq_or_lt_of_le hs.2 with h|h
      · rw [h,one_smul,hend] at hzero
        exact False.elim (hzn hzero)
      · exact h
    have hyform : y=s • (-d) := by
      have h := eq_neg_of_add_eq_zero_left hzero
      simpa only [smul_neg] using h
    have hzform : z=(1-s) • d := by
      rw [←hend,hyform,smul_neg,sub_smul,one_smul]
      abel
    have hnd : Tangent x (-d) := by
      simpa using tangentScaled x d (-1:ℝ) hd
    have hneg := neg_ne_zero.mpr hdn
    have hnegE := energyEulerActual F x (-d) hx hnd hneg
    have hposE := energyEulerActual F x d hx hd hdn
    have h1 : fderiv ℝ (energy F.F x) y d =
        -s*(2*energy F.F x (-d)) := by
      rw [hyform,energyDerivativePositiveScale F x (-d) d s hx hnd hd hneg hs0]
      have hh : fderiv ℝ (energy F.F x) (-d) d=
          -(fderiv ℝ (energy F.F x) (-d) (-d)) := by rw [map_neg,neg_neg]
      rw [hh,hnegE]
      ring
    have h2 : fderiv ℝ (energy F.F x) z d=(1-s)*(2*energy F.F x d) := by
      rw [hzform,energyDerivativePositiveScale F x d d (1-s) hx hd hd hdn (sub_pos.mpr hs1),hposE]
    have hE1 : 0<energy F.F x (-d) := by unfold energy; have := F.positive x (-d) hx hnd hneg; positivity
    have hE2 : 0<energy F.F x d := by unfold energy; have := F.positive x d hx hd hdn; positivity
    change fderiv ℝ (energy F.F x) y d<fderiv ℝ (energy F.F x) z d
    rw [h1,h2]
    exact (mul_neg_of_neg_of_pos (neg_neg_of_pos hs0) (by positivity)).trans
      (mul_pos (sub_pos.mpr hs1) (by positivity))
  · let g := fun t : ℝ => fderiv ℝ (energy F.F x) (y+t • d) d
    have hg : ∀ t∈Set.Icc (0:ℝ) 1,
        HasDerivAt g (fibreHessian F.F x (y+t • d) d d) t := by
      intro t ht
      exact affineEnergyDerivativeGeneral F x y d hx hy hd t
        (fun h => hcross ⟨t,ht,h⟩)
    have hc : ContinuousOn g (Set.Icc 0 1) :=
      fun t ht => (hg t ht).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ g (Set.Ioo 0 1) :=
      fun t ht => (hg t ⟨ht.1.le,ht.2.le⟩).differentiableAt.differentiableWithinAt
    obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope g (by norm_num : (0:ℝ)<1) hc hdiff
    have hp := F.strongConvex x (y+t • d) d hx (tangentAffine x y d hy hd t)
      (fun h => hcross ⟨t,⟨ht.1.le,ht.2.le⟩,h⟩) hd hdn
    rw [(hg t ⟨ht.1.le,ht.2.le⟩).deriv] at he
    norm_num at he
    have hpos : 0<g 1-g 0 := by rw [←he]; exact hp
    have hpair : g 0=fderiv ℝ (energy F.F x) y d := by simp [g]
    have hpair' : g 1=fderiv ℝ (energy F.F x) z d := by simp [g,hend]
    rw [hpair,hpair'] at hpos
    exact sub_pos.mp hpos

theorem intrinsicGradientInjectiveSlit {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (x : Vec ι) (hx : OnSphere x)
    (y z : tangentSubmodule x) (hy : y.val≠0) (hz : z.val≠0)
    (h : intrinsicGradient F x hx y=intrinsicGradient F x hx z) :
    y=z := by
  by_contra hne
  have hne' : y.val≠z.val := fun he => hne (Subtype.ext he)
  let d := z-y
  have hpair := gradientPairingStrictMonotonic F x y.val z.val hx y.property z.property hy hz hne'
  change fderiv ℝ (energy F.F x) y.val d.val <
    fderiv ℝ (energy F.F x) z.val d.val at hpair
  rw [←intrinsicGradientPairing F x hx y d,←intrinsicGradientPairing F x hx z d,h] at hpair
  exact (lt_irrefl _) hpair

end
end HomogeneousRanders
