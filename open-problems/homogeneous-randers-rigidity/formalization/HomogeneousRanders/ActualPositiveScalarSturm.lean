import HomogeneousRanders.ActualGlobalScalarGeneral
import HomogeneousRanders.ActualExpNoConjugateContradiction

/-! The positive scalar flag curvature assertion in the final
consequences section: constructive comparison with sin(c t).
Only a real mean-value theorem and positivity before the first
zero are needed. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set

theorem actualScalarSturmPositiveZero (κ g gp : ℝ→ℝ) (c : ℝ) (hc : 0<c)
    (hg : ∀ t,HasDerivAt g (gp t) t) (hgp : ∀ t,HasDerivAt gp (-κ t*g t) t)
    (hg0 : g 0=0) (hgp0 : gp 0=1)
    (hK : ∀ t∈Icc 0 (Real.pi/c), c^2≤κ t) :
    ∃ t,0<t ∧ t≤Real.pi/c ∧ g t=0 := by
  let T := Real.pi/c
  have hT : 0<T := div_pos Real.pi_pos hc
  by_contra! hNo
  have hzero : ∀ t,0<t→t≤T→g t≠0 := fun t ht htT=>hNo t ht htT
  have hpos : ∀ t,0<t→t<T→0<g t :=
    scalarFirstZeroPositive g gp T hT hg0 hgp0 hg (fun t ht htT=>hzero t ht htT.le)
  have hGT : 0<g T := by
    by_contra! hneg
    have hm : 0<T/2 := by linarith
    have hmT : T/2<T := by linarith
    have hGm := hpos (T/2) hm hmT
    have hGC : Continuous g := continuous_iff_continuousAt.mpr (fun t=>(hg t).continuousAt)
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc' hmT.le hGC.continuousOn
      (show (0:ℝ)∈Icc (g T) (g (T/2)) from ⟨hneg,hGm.le⟩)
    exact hzero u (hm.trans_le hu.1) hu.2 he
  let W := fun t=>gp t*Real.sin (c*t)-g t*(c*Real.cos (c*t))
  have hW : ∀ t,HasDerivAt W ((c^2-κ t)*g t*Real.sin (c*t)) t := by
    intro t
    have hct : HasDerivAt (fun s : ℝ=>c*s) c t := by simpa using (hasDerivAt_id t).const_mul c
    have hs := (Real.hasDerivAt_sin (c*t)).comp t hct
    have hco := ((Real.hasDerivAt_cos (c*t)).comp t hct).const_mul c
    have hd := ((hgp t).mul hs).sub ((hg t).mul hco)
    convert hd using 1; simp only [Function.comp_apply]; ring
  have hWC : Continuous W := continuous_iff_continuousAt.mpr (fun t=>(hW t).continuousAt)
  obtain ⟨u,hu,hslope⟩ := exists_deriv_eq_slope W hT hWC.continuousOn
    (fun t ht=>(hW t).differentiableAt.differentiableWithinAt)
  have hcut : c*u<Real.pi := by
    have hh : u<Real.pi/c := hu.2
    simpa [mul_comm] using (lt_div_iff₀ hc).mp hh
  have hsu := Real.sin_pos_of_pos_of_lt_pi (mul_pos hc hu.1) hcut
  have hder : (c^2-κ u)*g u*Real.sin (c*u)≤0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hK u ⟨hu.1.le,hu.2.le⟩)) (hpos u hu.1 hu.2).le) hsu.le
  rw [(hW u).deriv] at hslope
  have hW0 : W 0=0 := by simp [W,hg0]
  have hct : c*T=Real.pi := by dsimp [T]; field_simp [hc.ne']
  have hWT : W T=c*g T := by simp [W,hct,Real.sin_pi,Real.cos_pi]; ring
  rw [hW0,hWT,sub_zero,sub_zero] at hslope
  have hsl : 0<(c*g T)/T := div_pos (mul_pos hc hGT) hT
  linarith

theorem actualSpherePositiveScalarConjugate {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (hflag : ScalarFlag n F) (hn : 2≤n)
    (γ : ℝ→Vec ι) (hγ : UnitGeodesic n F γ) (c : ℝ) (hc : 0<c)
    (hK : ∀ t∈Icc 0 (Real.pi/c),c^2≤actualGlobalScalarGeneral F hflag hn γ hγ t) :
    ∃ t,0<t ∧ t≤Real.pi/c ∧ ConjugateAt n F γ t := by
  obtain ⟨f,fp,g,gp,hf0,hfp0,hg0,hgp0,hf,hfp,hg,hgp,hW,hiff⟩ :=
    actualGeneralScalarFundamental F hflag hn γ hγ
  obtain ⟨t,ht,htB,hzero⟩ := actualScalarSturmPositiveZero
    (actualGlobalScalarGeneral F hflag hn γ hγ) g gp c hc hg hgp hg0 hgp0 hK
  exact ⟨t,ht,htB,(hiff t).mpr hzero⟩

end
end HomogeneousRanders
