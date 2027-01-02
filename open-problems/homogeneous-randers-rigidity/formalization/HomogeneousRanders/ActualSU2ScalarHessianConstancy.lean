import HomogeneousRanders.ActualSU2ScalarHessianGradient

/-! Mixed partials of the actual body gradient give
d_z(c) U = d_theta(c) W. The coordinate tangent vectors are
linearly independent on the open longitude-height cylinder. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

set_option maxHeartbeats 900000 in
theorem vectorMixedPartialRealProd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ × ℝ → E) (a b : ℝ)
    (hs : ContDiffAt ℝ ∞ g (a,b)) :
    deriv (fun z => deriv (fun t => g (t,z)) a) b =
    deriv (fun t => deriv (fun z => g (t,z)) b) a := by
  let u : ℝ×ℝ := (1,0)
  let v : ℝ×ℝ := (0,1)
  have hs2 : ContDiffAt ℝ 2 g (a,b) := hs.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))
  have hsym := hs2.isSymmSndFDerivAt (by simp)
  have hd := (hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hmap1 : HasDerivAt (fun z : ℝ => (a,z)) v b := by
    simpa [v] using (hasDerivAt_const b a).prodMk (hasDerivAt_id b)
  have hmap2 : HasDerivAt (fun t : ℝ => (t,b)) u a := by
    simpa [u] using (hasDerivAt_id a).prodMk (hasDerivAt_const a b)
  have h1 := (hd.hasFDerivAt.comp_hasDerivAt b hmap1).clm_apply
    (hasDerivAt_const b u)
  have h2 := (hd.hasFDerivAt.comp_hasDerivAt a hmap2).clm_apply
    (hasDerivAt_const a v)
  have hsa : ContDiffAt ℝ 1 g (a,b) := hs.of_le (WithTop.coe_le_coe.mpr (le_top : (1:ℕ∞) ≤ ⊤))
  have hn : ∀ᶠ p in nhds (a,b), DifferentiableAt ℝ g p := by
    filter_upwards [hsa.eventually (by norm_num)] with p hp
    exact hp.differentiableAt (by norm_num)
  have hm1 : Tendsto (fun z : ℝ => (a,z)) (nhds b) (nhds (a,b)) :=
    hmap1.continuousAt
  have hm2 : Tendsto (fun t : ℝ => (t,b)) (nhds a) (nhds (a,b)) :=
    hmap2.continuousAt
  have he1 : (fun z => fderiv ℝ g (a,z) u) =ᶠ[nhds b]
    (fun z => deriv (fun t => g (t,z)) a) := by
    filter_upwards [hm1.eventually hn] with z h
    have hh : HasDerivAt (fun t : ℝ => (t,z)) u a := by
      simpa [u] using (hasDerivAt_id a).prodMk (hasDerivAt_const a z)
    exact (h.hasFDerivAt.comp_hasDerivAt a hh).deriv.symm
  have he2 : (fun t => fderiv ℝ g (t,b) v) =ᶠ[nhds a]
    (fun t => deriv (fun z => g (t,z)) b) := by
    filter_upwards [hm2.eventually hn] with t h
    have hh : HasDerivAt (fun z : ℝ => (t,z)) v b := by
      simpa [v] using (hasDerivAt_const b t).prodMk (hasDerivAt_id b)
    exact (h.hasFDerivAt.comp_hasDerivAt b hh).deriv.symm
  simp only [map_zero,add_zero] at h1 h2
  rw [(h1.congr_of_eventuallyEq he1.symm).deriv,(h2.congr_of_eventuallyEq he2.symm).deriv]
  exact hsym v u

def su2CylinderMixedDirection (θ z : ℝ) : Vec (Fin 3) :=
  fun i => if i.val=0 then z/Real.sqrt (1-z^2)*Real.sin θ
    else if i.val=1 then -z/Real.sqrt (1-z^2)*Real.cos θ else 0

theorem su2CylinderThetaHeightDerivative (θ z : ℝ) (hz : -1<z) (hz' : z<1) :
    HasDerivAt (fun b => su2BodyTheta θ b) (su2CylinderMixedDirection θ z) z := by
  have hp : 0<1-z^2 := by nlinarith
  have hr := ((hasDerivAt_const z (1:ℝ)).sub ((hasDerivAt_id z).pow 2)).sqrt (ne_of_gt hp)
  have hr' : HasDerivAt (fun r => Real.sqrt (1-r^2)) (-z/Real.sqrt (1-z^2)) z := by
    convert hr using 1
    simp only [Pi.sub_apply,Pi.pow_apply,id_eq]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hp)]
    ring
  apply hasDerivAt_pi.2
  intro i
  fin_cases i
  · simpa [su2BodyTheta,su2CylinderMixedDirection,neg_mul,mul_neg,neg_div] using
      hr'.neg.mul_const (Real.sin θ)
  · simpa [su2BodyTheta,su2CylinderMixedDirection] using hr'.mul_const (Real.cos θ)
  · exact hasDerivAt_const z (0:ℝ)

theorem su2CylinderHeightThetaDerivative (θ z : ℝ) :
    HasDerivAt (fun a => su2BodyHeight a z) (su2CylinderMixedDirection θ z) θ := by
  apply hasDerivAt_pi.2
  intro i
  fin_cases i
  · simpa [su2BodyHeight,su2CylinderMixedDirection,neg_mul,mul_neg,neg_div] using
      (Real.hasDerivAt_cos θ).const_mul (-z/Real.sqrt (1-z^2))
  · simpa [su2BodyHeight,su2CylinderMixedDirection] using
      (Real.hasDerivAt_sin θ).const_mul (-z/Real.sqrt (1-z^2))
  · exact hasDerivAt_const θ (1:ℝ)

theorem su2CylinderDirectionSmoothPair (θ z : ℝ) (hz : -1<z) (hz' : z<1) :
    ContDiffAt ℝ ∞ (fun p : ℝ×ℝ => bodyDirection p.1 p.2) (θ,z) := by
  have hp : 0<1-z^2 := by nlinarith
  have hr : ContDiffAt ℝ ∞ (fun p : ℝ×ℝ => Real.sqrt (1-p.2^2)) (θ,z) :=
    (by fun_prop : ContDiffAt ℝ ∞ (fun p : ℝ×ℝ => 1-p.2^2) (θ,z)).sqrt (ne_of_gt hp)
  apply contDiffAt_pi.2
  intro i
  fin_cases i
  · exact hr.mul ((Real.contDiff_cos.contDiffAt).comp _ contDiffAt_fst)
  · exact hr.mul ((Real.contDiff_sin.contDiffAt).comp _ contDiffAt_fst)
  · exact contDiffAt_snd

theorem actualSU2CylinderGradientSmoothPair (F : SphereMetric (QIndex 1))
    (θ z : ℝ) (hz : -1<z) (hz' : z<1) :
    ContDiffAt ℝ ∞ (fun p : ℝ×ℝ => su2BodyGrad F (bodyDirection p.1 p.2)) (θ,z) := by
  have h := actualSU2BodySupportSmooth F _ (su2BodyDirectionUnit θ z hz hz')
  have hg : ContDiffAt ℝ ∞ (su2BodyGrad F) (bodyDirection θ z) :=
    (roundGradientLinear (ι:=Fin 3)).toContinuousLinearMap.contDiff.contDiffAt.comp _
      (h.fderiv_right (by simp))
  exact hg.comp (f := fun p : ℝ × ℝ => bodyDirection p.1 p.2) (θ,z) (su2CylinderDirectionSmoothPair θ z hz hz')

theorem actualSU2CylinderHessianScalarSmoothPair (F : SphereMetric (QIndex 1))
    (θ z : ℝ) (hz : -1<z) (hz' : z<1) :
    ContDiffAt ℝ ∞ (fun p : ℝ×ℝ => su2CylinderHessianScalar F p.1 p.2) (θ,z) := by
  have h := actualSU2BodySupportSmooth F _ (su2BodyDirectionUnit θ z hz hz')
  have hB := (h.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  have hB' := hB.comp (f := fun p : ℝ × ℝ => bodyDirection p.1 p.2) (θ,z) (su2CylinderDirectionSmoothPair θ z hz hz')
  have hp : 0<1-z^2 := by nlinarith
  have hr : ContDiffAt ℝ ∞ (fun p : ℝ×ℝ => Real.sqrt (1-p.2^2)) (θ,z) :=
    (by fun_prop : ContDiffAt ℝ ∞ (fun p : ℝ×ℝ => 1-p.2^2) (θ,z)).sqrt (ne_of_gt hp)
  have hU : ContDiffAt ℝ ∞ (fun p : ℝ×ℝ => su2BodyTheta p.1 p.2) (θ,z) := by
    apply contDiffAt_pi.2
    intro i
    fin_cases i
    · exact hr.neg.mul (Real.contDiff_sin.contDiffAt.comp _ contDiffAt_fst)
    · exact hr.mul (Real.contDiff_cos.contDiffAt.comp _ contDiffAt_fst)
    · exact contDiffAt_const
  unfold su2CylinderHessianScalar su2BodyHessian
  exact ((hB'.clm_apply hU).clm_apply hU).div (by fun_prop) (ne_of_gt hp)

theorem actualSU2CylinderScalarPartialZero (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F)
    (hB : ∀ n : Vec (Fin 3), dot n n=1 → ∃ c : ℝ,
      ∀ a b, dot n a=0 → dot n b=0 → su2BodyHessian F n a b=c*dot a b)
    (θ z : ℝ) (hz : -1<z) (hz' : z<1) :
    deriv (fun a => su2CylinderHessianScalar F a z) θ=0 ∧
    deriv (fun b => su2CylinderHessianScalar F θ b) z=0 := by
  let c := su2CylinderHessianScalar F
  let G := fun p : ℝ×ℝ => su2BodyGrad F (bodyDirection p.1 p.2)
  have hm := vectorMixedPartialRealProd G θ z
    (actualSU2CylinderGradientSmoothPair F θ z hz hz')
  have hs := actualSU2CylinderHessianScalarSmoothPair F θ z hz hz'
  have hct := (hs.comp θ (by fun_prop : ContDiffAt ℝ ∞
      (fun a : ℝ => (a,z)) θ)).differentiableAt (by simp)
  have hcz := (hs.comp z (by fun_prop : ContDiffAt ℝ ∞
      (fun b : ℝ => (θ,b)) z)).differentiableAt (by simp)
  have h1 := hcz.hasDerivAt.smul (su2CylinderThetaHeightDerivative θ z hz hz')
  have h2 := hct.hasDerivAt.smul (su2CylinderHeightThetaDerivative θ z)
  have he1 : (fun b => c θ b • su2BodyTheta θ b) =ᶠ[nhds z]
      (fun b => deriv (fun a => G (a,b)) θ) := by
    filter_upwards [lt_mem_nhds hz,gt_mem_nhds hz'] with b hb hb'
    exact (actualSU2CylinderScalarGradientRates F hF θ b hb hb'
      (hB _ (su2BodyDirectionUnit θ b hb hb'))).1.deriv.symm
  have he2 : (fun a => c a z • su2BodyHeight a z) =
      (fun a => deriv (fun b => G (a,b)) z) := by
    funext a
    exact (actualSU2CylinderScalarGradientRates F hF a z hz hz'
      (hB _ (su2BodyDirectionUnit a z hz hz'))).2.deriv.symm
  rw [(h1.congr_of_eventuallyEq he1.symm).deriv,(h2.congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq he2.symm)).deriv] at hm
  have hh : deriv (fun b => c θ b) z • su2BodyTheta θ z+(0:ℝ) • su2BodyHeight θ z=
      (0:ℝ) • su2BodyTheta θ z+deriv (fun a => c a z) θ • su2BodyHeight θ z := by
    simp only [zero_smul,add_zero,zero_add]
    exact add_left_cancel hm
  exact ⟨(su2CylinderCoordinatesUnique θ z hz hz' _ _ _ _ hh).2.symm,
    (su2CylinderCoordinatesUnique θ z hz hz' _ _ _ _ hh).1⟩

end
end HomogeneousRanders
