import HomogeneousRanders.ActualSU2ScalarHessianConstancy
import HomogeneousRanders.ActualSU2MeanIntegrability
import HomogeneousRanders.CalculusBridge

/-! Integrate the mixed-partial conclusion on the actual connected
open cylinder. Both partials of c vanish, then both partials of
the actual support gradient minus c times the direction vanish.
The two poles are recovered by continuity. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology Set

theorem zeroDerivativeConstMinusOneOne (f : ℝ → ℝ)
    (h : ∀ x, -1<x → x<1 → HasDerivAt f 0 x) (x y : ℝ)
    (hx : -1<x) (hx' : x<1) (hy : -1<y) (hy' : y<1) :
    f x=f y := by
  let g := fun t : ℝ => f (2*t-1)
  have hg : ∀ t, 0<t → t<1 → HasDerivAt g 0 t := by
    intro t ht ht'
    have ha : HasDerivAt (fun u : ℝ => 2*u-1) 2 t :=
      by simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
    simpa [g] using (h (2*t-1) (by linarith) (by linarith)).comp t ha
  have he := zeroDerivativeConst01 g hg ((x+1)/2) ((y+1)/2)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have h1 : 2*((x+1)/2)-1=x := by ring
  have h2 : 2*((y+1)/2)-1=y := by ring
  simpa [g,h1,h2] using he

theorem actualSU2CylinderScalarConstant (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F)
    (hB : ∀ n : Vec (Fin 3), dot n n=1 → ∃ c : ℝ,
      ∀ a b, dot n a=0 → dot n b=0 → su2BodyHessian F n a b=c*dot a b)
    (θ z : ℝ) (hz : -1<z) (hz' : z<1) :
    su2CylinderHessianScalar F θ z=su2CylinderHessianScalar F 0 0 := by
  let c := su2CylinderHessianScalar F
  have h₁ : ∀ a : ℝ, HasDerivAt (fun t => c t z) 0 a := by
    intro a
    have hs := actualSU2CylinderHessianScalarSmoothPair F a z hz hz'
    have hd := (hs.comp a (by fun_prop : ContDiffAt ℝ ∞
      (fun t : ℝ => (t,z)) a)).differentiableAt (by simp)
    have he := hd.hasDerivAt
    rw [←(actualSU2CylinderScalarPartialZero F hF hB a z hz hz').1]
    exact he
  have h₂ : ∀ b : ℝ, -1<b → b<1 → HasDerivAt (fun t => c 0 t) 0 b := by
    intro b hb hb'
    have hs := actualSU2CylinderHessianScalarSmoothPair F 0 b hb hb'
    have hd := (hs.comp b (by fun_prop : ContDiffAt ℝ ∞
      (fun t : ℝ => ((0:ℝ),t)) b)).differentiableAt (by simp)
    have he := hd.hasDerivAt
    change HasDerivAt (fun t => su2CylinderHessianScalar F 0 t) (deriv (fun t => su2CylinderHessianScalar F 0 t) b) b at he
    rw [(actualSU2CylinderScalarPartialZero F hF hB 0 b hb hb').2] at he
    exact he
  calc
    c θ z=c 0 z := is_const_of_deriv_eq_zero
      (fun a => (h₁ a).differentiableAt) (fun a => (h₁ a).deriv) θ 0
    _=c 0 0 := zeroDerivativeConstMinusOneOne _ h₂ z 0 hz hz' (by norm_num) (by norm_num)

def su2ScalarHessianCenter (F : SphereMetric (QIndex 1)) : Vec (Fin 3) :=
  su2BodyGrad F (bodyDirection 0 0)-su2CylinderHessianScalar F 0 0 • bodyDirection 0 0

theorem actualSU2ScalarHessianCenterCylinder (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F)
    (hB : ∀ n : Vec (Fin 3), dot n n=1 → ∃ c : ℝ,
      ∀ a b, dot n a=0 → dot n b=0 → su2BodyHessian F n a b=c*dot a b)
    (θ z : ℝ) (hz : -1<z) (hz' : z<1) :
    su2BodyGrad F (bodyDirection θ z)=su2ScalarHessianCenter F+
      su2CylinderHessianScalar F 0 0 • bodyDirection θ z := by
  let c := su2CylinderHessianScalar F 0 0
  let g := fun a b => su2BodyGrad F (bodyDirection a b)-c • bodyDirection a b
  have h₁ : ∀ a : ℝ, HasDerivAt (fun t => g t z) 0 a := by
    intro a
    have h := (actualSU2CylinderScalarGradientRates F hF a z hz hz'
      (hB _ (su2BodyDirectionUnit a z hz hz'))).1
    rw [actualSU2CylinderScalarConstant F hF hB a z hz hz'] at h
    simpa [g,c] using h.sub ((su2BodyThetaDerivative a z).const_smul c)
  have h₂ : ∀ b : ℝ, -1<b → b<1 → HasDerivAt (fun t => g 0 t) 0 b := by
    intro b hb hb'
    have h := (actualSU2CylinderScalarGradientRates F hF 0 b hb hb'
      (hB _ (su2BodyDirectionUnit 0 b hb hb'))).2
    rw [actualSU2CylinderScalarConstant F hF hB 0 b hb hb'] at h
    simpa [g,c] using h.sub ((su2BodyHeightDerivative 0 b hb hb').const_smul c)
  have he : g θ z=g 0 0 := by
    funext i
    let e : Vec (Fin 3) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have ht : ∀ a, HasDerivAt (fun t => g t z i) 0 a := by
      intro a
      simpa [e] using e.hasFDerivAt.comp_hasDerivAt a (h₁ a)
    have hh : ∀ b, -1<b → b<1 → HasDerivAt (fun t => g 0 t i) 0 b := by
      intro b hb hb'
      simpa [e] using e.hasFDerivAt.comp_hasDerivAt b (h₂ b hb hb')
    exact (is_const_of_deriv_eq_zero (fun a => (ht a).differentiableAt)
      (fun a => (ht a).deriv) θ 0).trans
        (zeroDerivativeConstMinusOneOne _ hh z 0 hz hz' (by norm_num) (by norm_num))
  exact sub_eq_iff_eq_add.mp he

theorem actualSU2ScalarHessianSupportCylinder (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F)
    (hB : ∀ n : Vec (Fin 3), dot n n=1 → ∃ c : ℝ,
      ∀ a b, dot n a=0 → dot n b=0 → su2BodyHessian F n a b=c*dot a b)
    (θ z : ℝ) (hz : -1<z) (hz' : z<1) :
    bodySupport F (bodyDirection θ z)=su2CylinderHessianScalar F 0 0+
      dot (su2ScalarHessianCenter F) (bodyDirection θ z) := by
  have hn := su2BodyDirectionUnit θ z hz hz'
  rw [←su2BodySupportGradientPairRadial F hF _ hn,
      actualSU2ScalarHessianCenterCylinder F hF hB θ z hz hz',
      dotAddLeft,dotSmulLeft,hn,mul_one,add_comm]

theorem actualSU2ScalarHessianSupportClosedCylinder (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F)
    (hB : ∀ n : Vec (Fin 3), dot n n=1 → ∃ c : ℝ,
      ∀ a b, dot n a=0 → dot n b=0 → su2BodyHessian F n a b=c*dot a b)
    (θ z : ℝ) (hz : -1≤z) (hz' : z≤1) :
    bodySupport F (bodyDirection θ z)=su2CylinderHessianScalar F 0 0+
      dot (su2ScalarHessianCenter F) (bodyDirection θ z) := by
  let c := su2CylinderHessianScalar F 0 0
  let w := su2ScalarHessianCenter F
  let f := fun b => bodySupport F (bodyDirection θ b)
  let g := fun b => c+dot w (bodyDirection θ b)
  have hdir : Continuous (fun b => bodyDirection θ b) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [bodyDirection] <;> fun_prop
  have hn : ∀ b ∈ Icc (-1:ℝ) 1, dot (bodyDirection θ b) (bodyDirection θ b)=1 := by
    intro b hb
    rcases eq_or_lt_of_le hb.1 with he | hl
    · rw [←he,su2BodyDirectionAtSouth]
      exact su2SouthUnit
    rcases eq_or_lt_of_le hb.2 with he | hu
    · rw [he,su2BodyDirectionAtNorth]
      exact su2NorthUnit
    exact su2BodyDirectionUnit θ b hl hu
  have hf : ContinuousAt f z :=
    (actualSU2BodySupportSmooth F _ (hn z ⟨hz,hz'⟩)).continuousAt.comp
      hdir.continuousAt
  have hg : Continuous g := by unfold g dot; fun_prop
  let l := nhdsWithin z (Ioo (-1:ℝ) 1)
  have hne : NeBot l := by
    unfold l
    rw [←mem_closure_iff_nhdsWithin_neBot,closure_Ioo (by norm_num : (-1:ℝ)≠1)]
    exact ⟨hz,hz'⟩
  haveI := hne
  have he : f=ᶠ[l] g := by
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact actualSU2ScalarHessianSupportCylinder F hF hB θ b hb.1 hb.2
  exact tendsto_nhds_unique ((hf.tendsto.mono_left nhdsWithin_le_nhds).congr' he)
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

end
end HomogeneousRanders
