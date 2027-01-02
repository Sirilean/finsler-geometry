import HomogeneousRanders.ActualLocalChartJacobiGram

/-! Linearity of the actual normal Jacobi equation extends the
constructed unit imaginary isotropy generators to every generator. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology

theorem normalJacobiRealScale {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (γ J : ℝ → Vec ι) (a : ℝ)
    (hγ : UnitGeodesic n F γ) (hJ : NormalJacobi n F γ J) :
    NormalJacobi n F γ (fun r => a • J r) := by
  refine ⟨contDiff_const.smul hJ.1,?_,?_⟩
  · intro t
    have hn := hJ.2.1 t
    constructor
    · change dot (γ t) (a • J t)=0
      rw [dotSwapActual,dotSmulLeft,dotSwapActual,show dot (γ t) (J t)=0 from hn.1,mul_zero]
    · rw [fibreHessianSmulSecond,hn.2,mul_zero]
  · intro C t ht
    let q := fun r => C.Y (γ r)
    let j := fun r => fderiv ℝ C.Y (γ r) (J r)
    let k := fun r => fderiv ℝ C.Y (γ r) (a • J r)
    have hk : k=(fun r => a • j r) := by funext r; exact map_smul _ _ _
    have hjs := actualChartJacobiSmooth F C γ J hγ hJ t ht
    have hfirst : deriv k t=a • deriv j t := by
      rw [hk]
      exact ((hjs.differentiableAt (by simp)).hasDerivAt.const_smul a).deriv
    have hevent : deriv k =ᶠ[nhds t] (fun r => a • deriv j r) := by
      have h1 : ContDiffAt ℝ 1 j t := hjs.of_le (by simp)
      have hdiff := h1.eventually (by simp)
      filter_upwards [hdiff] with r hr
      rw [hk]
      exact ((hr.differentiableAt (by simp)).hasDerivAt.const_smul a).deriv
    have hsecond : deriv (deriv k) t=a • deriv (deriv j) t := by
      rw [hevent.deriv_eq]
      have hd : ContDiffAt ℝ (⊤ : ℕ∞) (deriv j) t := (hjs.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
      exact ((hd.differentiableAt (by simp)).hasDerivAt.const_smul a).deriv
    change deriv (deriv k) t=(-2:ℝ) •
      (fderiv ℝ (fun p => spray (chartEnergy F C) p (deriv q t)) (q t) (k t)+
       fderiv ℝ (spray (chartEnergy F C) (q t)) (deriv q t) (deriv k t))
    rw [hsecond,hJ.2.2 C t ht,hfirst,hk,map_smul,map_smul,←smul_add,smul_comm]

theorem actualNormalJacobiIsotropy {k : ℕ}
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (n : ℕ) (hAtlas : HasAtlas (ι:=QIndex k) n)
    (e : QVec k) (he : qHerm e e=Q4.one) (ξ : Q4)
    (hξ : Q4.Imaginary ξ)
    (γ : ℝ → Vec (QIndex k)) (hγ : UnitGeodesic n F γ)
    (hzero : qHerm e (fromReal (γ 0))=Q4.zero) :
    NormalJacobi n F γ (fun r => qIsotropyField e ξ (γ r)) := by
  by_cases hξ0 : ξ=Q4.zero
  · let u : Q4 := ⟨0,1,0,0⟩
    have hu : Q4.Imaginary u := rfl
    have hu1 : Q4.sqNorm u=1 := by norm_num [u,Q4.sqNorm,Q4.ip]
    have hj := normalJacobiRealScale F γ (fun r => qIsotropyField e u (γ r)) 0 hγ
      (actualNormalJacobiUnitIsotropy F hF n hAtlas e he u hu hu1 γ hγ hzero)
    have hh : (fun r => (0:ℝ) • qIsotropyField e u (γ r))=
      (fun r => qIsotropyField e ξ (γ r)) := by
      funext r
      simp [hξ0,qIsotropyFieldZero]
    rwa [hh] at hj
  · let r := Real.sqrt (Q4.sqNorm ξ)
    have hr : 0<r := Real.sqrt_pos.mpr
      (lt_of_le_of_ne (Q4.sqNormNonneg ξ) (fun h => hξ0 (qSquareNormZero ξ h.symm)))
    let u := Q4.scale r⁻¹ ξ
    have hu : Q4.Imaginary u := by change r⁻¹*ξ.r=0; rw [show ξ.r=0 from hξ,mul_zero]
    have hu1 : Q4.sqNorm u=1 := by
      unfold u
      rw [qScaleNormSquare,←Real.sq_sqrt (Q4.sqNormNonneg ξ)]
      field_simp [ne_of_gt hr]
      rfl
    have hξu : ξ=Q4.scale r u := by
      unfold u
      apply Q4.extCoordinates <;> simp [Q4.scale] <;> field_simp [ne_of_gt hr]
    rw [hξu]
    simp only [qIsotropyFieldScale]
    exact normalJacobiRealScale F γ _ r hγ
      (actualNormalJacobiUnitIsotropy F hF n hAtlas e he u hu hu1 γ hγ hzero)

end
end HomogeneousRanders
