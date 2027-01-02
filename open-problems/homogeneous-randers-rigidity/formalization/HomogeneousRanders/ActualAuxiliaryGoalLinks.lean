import HomogeneousRanders.ActualSU2CommonEndpointRigidity
import HomogeneousRanders.ActualNavigationNormalHessian
import HomogeneousRanders.CalculusBridge
import HomogeneousRanders.ReciprocalAreaIntegral
import HomogeneousRanders.QuaternionicTransitive
import HomogeneousRanders.ActualMixedPhaseReconstruction
import HomogeneousRanders.ActualChartCoordinateReindex
import HomogeneousRanders.ActualRoundSphereAtlas

/-! Exact original auxiliary goal wrappers, using the already constructed
actual rigidity and elementary integration witnesses. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped Interval

theorem actualAffineTangentSupportFirstDerivative
    {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (A : Vec ι→Vec ι)
    (hNav : ∀ x p,OnSphere x→Tangent x p→support F.F x p=roundLength p+dot p (A x))
    (x p W : Vec ι) (hx : OnSphere x)
    (hp : Tangent x p) (hpn : p≠0) (hW : Tangent x W) :
    fderiv ℝ (support F.F x) p W=
      (roundLength p)⁻¹*dot p W+dot W (A x) := by
  have hH := (actualAmbientSupportSmooth F x p hx hp hpn).differentiableAt (by simp)
  have hD := hH.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) (affineHasDerivAt p W 0) (by simp)
  have hR := roundLengthDirectionalDerivative p W hpn
  have hpair : HasDerivAt (fun s : ℝ=>dot (p+s • W) (A x))
      (dot W (A x)) 0 := by
    have he : (fun s : ℝ=>dot (p+s • W) (A x))=
      (fun s=>dot p (A x)+s*dot W (A x)) := by
      funext s;rw [dotAddLeft,dotSmulLeft]
    rw [he]
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (dot W (A x))).const_add (dot p (A x))
  have he : (fun s : ℝ=>roundLength (p+s • W)+dot (p+s • W) (A x))=
      (fun s=>support F.F x (p+s • W)) := by
    funext s
    exact (hNav x _ hx (tangentAffine x p W hp hW s)).symm
  have hd := hR.fun_add hpair
  rw [he] at hd
  exact hD.unique hd

theorem actualAffineTangentSupportNormalHessian
    {ι : Type*} [Fintype ι]
    (F : SphereMetric ι) (A : Vec ι→Vec ι)
    (hNav : ∀ x p,OnSphere x→Tangent x p→support F.F x p=roundLength p+dot p (A x))
    (x p Z W : Vec ι) (hx : OnSphere x)
    (hp : Tangent x p) (hpp : dot p p=1)
    (hZ : Tangent x Z) (hW : Tangent x W)
    (hZp : dot p Z=0) (hWp : dot p W=0) :
    supportHessian F x p Z W=dot Z W := by
  let R := fun s : ℝ=>roundLength (p+s • Z)
  have hpn : p≠0 := by intro h;rw [h] at hpp;simp [dot] at hpp
  have hR0 : R 0=1 := by simp [R,roundLength,hpp]
  have hRd : HasDerivAt R 0 0 := by
    simpa [R,hZp] using roundLengthDirectionalDerivative p Z hpn
  have hpair : (fun s : ℝ=>dot (p+s • Z) W)=(fun s=>s*dot Z W) := by
    funext s;rw [dotAddLeft,dotSmulLeft,hWp,zero_add]
  have hpairD : HasDerivAt (fun s : ℝ=>dot (p+s • Z) W) (dot Z W) 0 := by
    rw [hpair];simpa using (hasDerivAt_id (0:ℝ)).mul_const (dot Z W)
  have hcoef := hRd.inv (by rw [hR0];norm_num)
  have hside := (hcoef.mul hpairD).add_const (dot W (A x))
  have hside' : HasDerivAt (fun s=> (R s)⁻¹*dot (p+s • Z) W+dot W (A x))
      (dot Z W) 0 := by
    convert hside using 1
    simp [hR0,hWp]
  have hHd := (actualAmbientSupportSmooth F x p hx hp hpn).fderiv_right (m:=(⊤ : ℕ∞)) (by simp) |>.differentiableAt (by simp)
  have hclm := hHd.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) (affineHasDerivAt p Z 0) (by simp)
  have horig : HasDerivAt (fun s : ℝ=>fderiv ℝ (support F.F x) (p+s • Z) W)
      (supportHessian F x p Z W) 0 := by
    simpa [supportHessian] using hclm.clm_apply (hasDerivAt_const (0:ℝ) W)
  have hnear : ∀ᶠ s : ℝ in nhds 0,p+s • Z≠0 := by
    have hc : Continuous (fun s : ℝ=>p+s • Z) := by fun_prop
    exact hc.continuousAt.eventually (isOpen_compl_singleton.mem_nhds (by simpa using hpn))
  have he : (fun s=> (R s)⁻¹*dot (p+s • Z) W+dot W (A x))
      =ᶠ[nhds 0](fun s=>fderiv ℝ (support F.F x) (p+s • Z) W) := by
    filter_upwards [hnear] with s hs
    exact (actualAffineTangentSupportFirstDerivative F A hNav x _ W hx
      (tangentAffine x p Z hp hZ s) hs hW).symm
  exact horig.unique (hside'.congr_of_eventuallyEq he.symm)


theorem actualBodyMeanGoal : BodyMeanGoal := by
  intro F hF hN hEnd
  let x := baseX (by decide : 1≤1)
  obtain ⟨a,ha,hh⟩ := hEnd x (quaternionicBaseXUnit (by decide : 1≤1))
  exact actualSU2BodyMeanUnderCommonEndpoint F hF hN.1.1 a hh

theorem actualBodyHessianGoal : BodyHessianGoal := by
  intro F hF hN hm x n u v hx hn hnn hu hup hv hvp
  obtain ⟨w,⟨hw,hwn,hW⟩,_⟩ := actualSU2TraceAreaMeanConclusion F hF hm
    (actualSU2IntegratedInvariantOrbitLower F hF hN)
  exact actualAffineTangentSupportNormalHessian F (fun z=>rightAct z w) hW
    x n u v hx hn hnn hu hv hup hvp

theorem actualReciprocalAreaIntegralGoal : ReciprocalAreaIntegralGoal := by
  intro l m hl hm
  let d := Real.sqrt (m/l)
  have hd : 0<d := Real.sqrt_pos.mpr (div_pos hm hl)
  have hd2 : d^2=m/l := Real.sq_sqrt (div_nonneg hm.le hl.le)
  have hld : l*d=Real.sqrt (l*m) := by
    have hs : (l*d)^2=(Real.sqrt (l*m))^2 := by
      rw [mul_pow,hd2,Real.sq_sqrt (mul_nonneg hl.le hm.le)]
      field_simp [hl.ne']
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
    · exact h
    · have hp := mul_pos hl hd
      have hq := Real.sqrt_pos.mpr (mul_pos hl hm)
      linarith
  have hden : ∀ t,l*(Real.cos t)^2+m*(Real.sin t)^2=l*reciprocalAreaQ 0 d t := by
    intro t
    unfold reciprocalAreaQ
    simp only [zero_mul,add_zero,mul_pow,hd2]
    field_simp [hl.ne']
  simp_rw [hden]
  have he : (fun t=>1/(l*reciprocalAreaQ 0 d t))=
      (fun t=>l⁻¹*(1/reciprocalAreaQ 0 d t)) := by
    funext t
    simp [one_div,mul_inv_rev,mul_comm]
  rw [he,intervalIntegral.integral_const_mul,reciprocalAreaIntegralExact 0 d hd,←hld]
  field_simp [hl.ne',hd.ne']

theorem actualLineTurnMatrixActionGoal : LineTurnMatrixActionGoal :=
  fun _ e z a=>lineTurnMatrixAction e z a

theorem actualTwoHorizontalUnitVectorsGoal : TwoHorizontalUnitVectorsGoal := by
  intro k x e f hx he hf hxe hxf
  exact sameCoefficientUnitary x e f he hf (hxe.trans hxf.symm)

theorem actualMixedPhaseGoal : MixedPhaseGoal := by
  intro k hk F hF hscalar γ x n e v y hγ hm hy hγ0 hγd
  let d := 4*k-1
  let J : QIndex k≃Fin (d+1) := Fintype.equivFinOfCardEq (by simp [QIndex,d];omega)
  have hAtlas : HasAtlas (ι:=QIndex k) (4*k-1) :=
    actualReindexAtlas J.symm (actualRoundSphereAtlas d)
  simpa only [imagCoordinates] using actualMixedPhaseWithAtlas hk F hF hAtlas hscalar
    γ x n e y v hγ hm hy hγ0 hγd

end
end HomogeneousRanders
