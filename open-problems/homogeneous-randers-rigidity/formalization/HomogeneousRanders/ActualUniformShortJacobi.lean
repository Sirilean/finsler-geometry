import HomogeneousRanders.ActualNormalJacobiInitialUniqueness
import HomogeneousRanders.ActualSphereActionSmoothRadialCoordinates

/-! Arbitrary smooth strongly convex sphere metrics have a genuine
uniform positive nonconjugate interval. Use the actual compact unit
tangent set, bounded derivative of the smooth spray extension and
Gronwall, then compare the actual angular variation with its initial
linear term. This requires no curvature sign or scalar flag premise. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff

theorem actualVariationNormBound {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (z u : Vec ι×Vec ι)
    (hz : z∈finslerUnitTangentLocus F) (M : ℝ) (hM : 0≤M)
    (hA : ∀ z∈finslerUnitTangentLocus F,‖fderiv ℝ P.A z‖≤M)
    (t : ℝ) (ht : t∈Icc 0 1) :
    ‖actualFamilyVariation P z u t‖≤Real.exp M*‖u‖ := by
  let W := actualFamilyVariation P z u
  have hD : ∀ r,HasDerivAt W (fderiv ℝ P.A (P.flow z r) (W r)) r := P.variation z u
  have hB : ∀ r∈Ico (0:ℝ) 1,‖fderiv ℝ P.A (P.flow z r) (W r)‖≤M*‖W r‖+0 := by
    intro r hr
    rw [add_zero]
    exact ((fderiv ℝ P.A (P.flow z r)).le_opNorm (W r)).trans
      (mul_le_mul_of_nonneg_right (hA _ (P.unitInvariant z hz r)) (norm_nonneg _))
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun r hr=>(hD r).continuousAt.continuousWithinAt)
    (fun r hr=>(hD r).hasDerivWithinAt)
    (show ‖W 0‖≤‖u‖ by rw [show W 0=u from actualFamilyVariationInitial P z u])
    hB t ht
  rw [gronwallBound_ε0,sub_zero] at hg
  calc
    ‖W t‖≤‖u‖*Real.exp (M*t) := hg
    _≤‖u‖*Real.exp M := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hM (sub_nonneg.mpr ht.2)])) (norm_nonneg _)
    _=Real.exp M*‖u‖ := mul_comm _ _

theorem actualAngularVariationLinearError {ι : Type*} [Fintype ι] {n : ℕ}
    {F : SphereMetric ι} {hAtlas : HasAtlas (ι:=ι) n}
    (P : ActualUnitFlowFamily F hAtlas) (x y u : Vec ι)
    (hx : OnSphere x) (hy : Tangent x y) (hu : Tangent x u) (hy1 : F.F x y=1)
    (hN : fibreHessian F.F x y y u=0)
    (M : ℝ) (hM : 0≤M) (hA : ∀ z∈finslerUnitTangentLocus F,‖fderiv ℝ P.A z‖≤M)
    (t : ℝ) (ht : t∈Icc 0 1) :
    ‖(actualFamilyVariation P (x,y) (0,u) t).1-t • u‖≤M*Real.exp M*t^2*‖u‖ := by
  let z := (x,y)
  let W := actualFamilyVariation P z (0,u)
  let J := fun r=> (W r).1
  have hz : z∈finslerUnitTangentLocus F := ⟨hx,hy,hy1⟩
  obtain ⟨hJ,hJ0,_,hJd⟩ := actualNormalAngularJacobi P x y u hx hy hu hy1 hN
  have hW0 : W 0=(0,u) := actualFamilyVariationInitial P z (0,u)
  have hD : ∀ r,HasDerivAt W (fderiv ℝ P.A (P.flow z r) (W r)) r := P.variation z (0,u)
  have hB : ∀ r∈Icc 0 1,‖fderiv ℝ P.A (P.flow z r) (W r)‖≤M*Real.exp M*‖u‖ := by
    intro r hr
    calc
      _≤M*‖W r‖ := ((fderiv ℝ P.A (P.flow z r)).le_opNorm (W r)).trans
        (mul_le_mul_of_nonneg_right (hA _ (P.unitInvariant z hz r)) (norm_nonneg _))
      _≤M*(Real.exp M*‖((0,u) : Vec ι×Vec ι)‖) :=
        mul_le_mul_of_nonneg_left (actualVariationNormBound P z (0,u) hz M hM hA r hr) hM
      _=M*Real.exp M*‖u‖ := by simp [mul_assoc]
  have hVel : ∀ r∈Icc 0 t,‖(W r).2-u‖≤M*Real.exp M*‖u‖*t := by
    intro r hr
    have h := radialCurveIncrementBound W (fun s=>fderiv ℝ P.A (P.flow z s) (W s))
      0 r (M*Real.exp M*‖u‖) hr.1 (fun s hs=>hD s)
      (fun s hs=>hB s ⟨hs.1,hs.2.trans (hr.2.trans ht.2)⟩)
    rw [hW0,sub_zero] at h
    calc
      ‖(W r).2-u‖≤‖W r-(0,u)‖ := by
        change ‖(W r).2-u‖≤max ‖(W r).1-0‖ ‖(W r).2-u‖
        exact le_max_right _ _
      _≤M*Real.exp M*‖u‖*r := h
      _≤M*Real.exp M*‖u‖*t := mul_le_mul_of_nonneg_left hr.2 (by positivity)
  have hJDer : ∀ r,HasDerivAt (fun s=>J s-s • u) ((W r).2-u) r := by
    intro r
    have hj := (hJ.1.differentiable (by simp) r).hasDerivAt
    rw [hJd r] at hj
    simpa using hj.sub ((hasDerivAt_id r).smul_const u)
  have h := radialCurveIncrementBound (fun s=>J s-s • u) (fun s=>(W s).2-u)
    0 t (M*Real.exp M*‖u‖*t) ht.1 (fun r hr=>hJDer r) hVel
  change J 0 = 0 at hJ0
  simp only [hJ0,zero_smul,sub_zero] at h
  convert h using 1; ring

theorem actualArbitrarySphereUniformShortNonconjugate {n : ℕ}
    (F : SphereMetric (Fin (n+1))) : ActualUniformShortNonconjugate F := by
  let hAtlas := actualRoundSphereAtlas n
  let P := actualUnitFlowFamily F hAtlas
  have hD : Continuous (fun z=>‖fderiv ℝ P.A z‖) :=
    (P.smoothA.fderiv_right (show 0+1≤∞ by simp)).continuous.norm
  obtain ⟨M,hM⟩ := (actualFinslerUnitTangentCompact F).bddAbove_image hD.continuousOn
  let K := max M 0
  have hK : 0≤K := le_max_right _ _
  have hB : ∀ z∈finslerUnitTangentLocus F,‖fderiv ℝ P.A z‖≤K :=
    fun z hz=>(hM ⟨z,hz,rfl⟩).trans (le_max_left _ _)
  let c := K*Real.exp K
  have hc : 0≤c := by positivity
  let T := min 1 (c+1)⁻¹
  have hT : 0<T := lt_min (by norm_num) (inv_pos.mpr (by linarith))
  refine ⟨T,hT,?_⟩
  intro γ hγ t ht htT hconj
  obtain ⟨J,hJ,hJ0,hJT,hJd⟩ := hconj
  let x := γ 0
  let y := deriv γ 0
  let u := deriv J 0
  have hz : (x,y)∈finslerUnitTangentLocus F := hγ.2.1 0
  have hγP := actualGeodesicIdentifiedWithUnitFlow F hAtlas P γ hγ
  have hEq : (fun t=>(P.flow (x,y) t).1)=γ := funext (fun t=>congrArg Prod.fst (hγP t))
  have hU : Tangent x u := actualTangentFieldDerivativeAtZero γ J 0
    (hγ.1.differentiable (by simp) 0) (hJ.1.differentiable (by simp) 0)
    (fun t=>(hJ.2.1 t).1) hJ0
  have huN := actualAmbientCovariantNormal F γ J hγ hJ hAtlas 0
  rw [actualAmbientCovariantAtZeroFieldAt F γ J hγ hJ hAtlas 0 hJ0] at huN
  let W := fun r=>(actualFamilyVariation P (x,y) (0,u) r).1
  obtain ⟨hW,hW0,hWd,_⟩ := actualNormalAngularJacobi P x y u hz.1 hz.2.1 hU hz.2.2 huN
  rw [hEq] at hW
  have he : W=J := actualNormalJacobiInitialUnique F hAtlas γ W J hγ hW hJ
    0 (hW0.trans hJ0.symm) hWd
  have ht1 : t∈Icc 0 1 := ⟨ht.le,htT.le.trans (min_le_left _ _)⟩
  have h := actualAngularVariationLinearError P x y u hz.1 hz.2.1 hU hz.2.2 huN K hK hB t ht1
  change ‖W t-t • u‖≤c*t^2*‖u‖ at h
  rw [he,hJT,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at h
  have hu0 : 0<‖u‖ := norm_pos_iff.mpr hJd
  have hcT : t<(c+1)⁻¹ := by
    exact htT.trans_le (min_le_right _ _)
  have hct : c*t<1 := by
    have hh : t*(c+1)<1 := (lt_div_iff₀ (by linarith : 0<c+1)).mp (by simpa [one_div] using hcT)
    nlinarith
  have hlt : c*t^2*‖u‖<t*‖u‖ := by
    calc
      _=(c*t)*(t*‖u‖) := by ring
      _<1*(t*‖u‖) := mul_lt_mul_of_pos_right hct (mul_pos ht hu0)
      _=_ := one_mul _
  exact (not_lt_of_ge h) hlt

end
end HomogeneousRanders
