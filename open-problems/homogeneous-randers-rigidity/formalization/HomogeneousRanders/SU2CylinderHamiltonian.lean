import HomogeneousRanders.SU2BodyCylinder

/-! Actual body support in longitude-height coordinates:
the normal covector readouts are its partial derivatives,
and the Hamiltonian vector field has zero coordinate divergence.
The area-preserving global flow is a further step. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff

def su2CylinderSupport (F : SphereMetric (QIndex 1)) (q : ℝ × ℝ) : ℝ :=
  bodySupport F (bodyDirection q.1 q.2)

def su2CylinderDTheta (F : SphereMetric (QIndex 1)) (θ z : ℝ) : ℝ :=
  fderiv ℝ (su2CylinderSupport F) (θ,z) (1,0)

def su2CylinderDHeight (F : SphereMetric (QIndex 1)) (θ z : ℝ) : ℝ :=
  fderiv ℝ (su2CylinderSupport F) (θ,z) (0,1)

theorem su2CylinderDirectionSmooth (θ z : ℝ) (hz : -1<z) (hz' : z<1) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => bodyDirection q.1 q.2) (θ,z) := by
  have hp : 0<1-z^2 := by nlinarith
  have hs : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Real.sqrt (1-q.2^2)) (θ,z) :=
    (contDiffAt_const.sub (contDiffAt_snd.pow 2)).sqrt (ne_of_gt hp)
  apply contDiffAt_pi.2
  intro i
  fin_cases i
  · exact hs.mul (Real.contDiff_cos.contDiffAt.comp _ contDiffAt_fst)
  · exact hs.mul (Real.contDiff_sin.contDiffAt.comp _ contDiffAt_fst)
  · exact contDiffAt_snd

theorem su2CylinderSupportSmooth (F : SphereMetric (QIndex 1)) (θ z : ℝ)
    (hz : -1<z) (hz' : z<1) :
    ContDiffAt ℝ ∞ (su2CylinderSupport F) (θ,z) :=
  (actualSU2BodySupportSmooth F (bodyDirection θ z) (su2BodyDirectionUnit θ z hz hz')).comp (f := fun q : ℝ × ℝ => bodyDirection q.1 q.2) (θ,z)
    (su2CylinderDirectionSmooth θ z hz hz')

theorem su2CylinderPartialReadouts (F : SphereMetric (QIndex 1)) (θ z : ℝ)
    (hz : -1<z) (hz' : z<1) :
    su2CylinderDTheta F θ z=dot (su2BodySphericalGrad F (bodyDirection θ z)) (su2BodyTheta θ z) ∧
    su2CylinderDHeight F θ z=dot (su2BodySphericalGrad F (bodyDirection θ z)) (su2BodyHeight θ z) := by
  let n := bodyDirection θ z
  let U := su2BodyTheta θ z
  let W := su2BodyHeight θ z
  let g := su2BodyGrad F n
  have hφ := (actualSU2BodySupportSmooth F n (su2BodyDirectionUnit θ z hz hz')).differentiableAt (by simp)
  have hB := (su2CylinderSupportSmooth F θ z hz hz').differentiableAt (by simp)
  have hθline : HasDerivAt (fun r : ℝ => (r,z)) (1,0) θ :=
    (hasDerivAt_id θ).prodMk (hasDerivAt_const θ z)
  have hzline : HasDerivAt (fun r : ℝ => (θ,r)) (0,1) z :=
    (hasDerivAt_const z θ).prodMk (hasDerivAt_id z)
  have hθ1 := hB.hasFDerivAt.comp_hasDerivAt θ hθline
  have hθ2 := hφ.hasFDerivAt.comp_hasDerivAt θ (su2BodyThetaDerivative θ z)
  have hz1 := hB.hasFDerivAt.comp_hasDerivAt z hzline
  have hz2 := hφ.hasFDerivAt.comp_hasDerivAt z (su2BodyHeightDerivative θ z hz hz')
  have hθ := hθ1.unique hθ2
  have hh := hz1.unique hz2
  have hbasis := su2BodyCylinderBasis θ z hz hz'
  constructor
  · change fderiv ℝ (su2CylinderSupport F) (θ,z) (1,0)=dot (g-(dot n g) • n) U
    rw [hθ,dotSubLeft,dotSmulLeft,hbasis.1,mul_zero,sub_zero]
    exact (roundGradientPairing _ _).symm
  · change fderiv ℝ (su2CylinderSupport F) (θ,z) (0,1)=dot (g-(dot n g) • n) W
    rw [hh,dotSubLeft,dotSmulLeft,hbasis.2.1,mul_zero,sub_zero]
    exact (roundGradientPairing _ _).symm

set_option maxHeartbeats 800000 in
theorem su2CylinderPartialCommute (F : SphereMetric (QIndex 1)) (θ z : ℝ)
    (hz : -1<z) (hz' : z<1) :
    deriv (fun r => su2CylinderDTheta F θ r) z=
      deriv (fun r => su2CylinderDHeight F r z) θ := by
  let H := su2CylinderSupport F
  have hs := su2CylinderSupportSmooth F θ z hz hz'
  have hθline : HasDerivAt (fun r : ℝ => (r,z)) (1,0) θ :=
    (hasDerivAt_id θ).prodMk (hasDerivAt_const θ z)
  have hzline : HasDerivAt (fun r : ℝ => (θ,r)) (0,1) z :=
    (hasDerivAt_const z θ).prodMk (hasDerivAt_id z)
  have hD := (hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hθ := (hD.hasFDerivAt.comp_hasDerivAt z hzline).clm_apply
    (hasDerivAt_const z (1,0))
  have hh := (hD.hasFDerivAt.comp_hasDerivAt θ hθline).clm_apply
    (hasDerivAt_const θ (0,1))
  unfold su2CylinderDTheta su2CylinderDHeight
  simp only [map_zero,add_zero] at hh hθ
  have hs2 : ContDiffAt ℝ 2 (su2CylinderSupport F) (θ,z) := hs.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))
  exact hθ.deriv.trans ((hs2.isSymmSndFDerivAt (by simp) (0,1) (1,0)).trans hh.deriv.symm)

set_option maxHeartbeats 800000 in
theorem su2CylinderHamiltonianDivergenceZero (F : SphereMetric (QIndex 1))
    (θ z : ℝ) (hz : -1<z) (hz' : z<1) :
    deriv (fun r => -2*su2CylinderDHeight F r z) θ+
      deriv (fun r => 2*su2CylinderDTheta F θ r) z=0 := by
  have hs := su2CylinderSupportSmooth F θ z hz hz'
  have hθline : HasDerivAt (fun r : ℝ => (r,z)) (1,0) θ :=
    (hasDerivAt_id θ).prodMk (hasDerivAt_const θ z)
  have hzline : HasDerivAt (fun r : ℝ => (θ,r)) (0,1) z :=
    (hasDerivAt_const z θ).prodMk (hasDerivAt_id z)
  have hD := (hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hθ := (hD.hasFDerivAt.comp_hasDerivAt z hzline).clm_apply
    (hasDerivAt_const z (1,0))
  have hh := (hD.hasFDerivAt.comp_hasDerivAt θ hθline).clm_apply
    (hasDerivAt_const θ (0,1))
  simp only [map_zero,add_zero] at hh hθ
  refine Eq.trans (congrArg₂ (· + ·) (hh.const_mul (-2)).deriv (hθ.const_mul 2).deriv) ?_
  have hs2 : ContDiffAt ℝ 2 (su2CylinderSupport F) (θ,z) := hs.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))
  dsimp only
  rw [hs2.isSymmSndFDerivAt (by simp) (0,1) (1,0)]
  ring

end
end HomogeneousRanders
