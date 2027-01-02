import HomogeneousRanders.ActualScalarConjugateEquivalence
import HomogeneousRanders.ActualSU2ScalarFundamental

/-! The actual first conjugate time of the true SU2 geodesic
is the first positive zero of its globally registered scalar
fundamental solution. The zero is simple, and approaching
from the positive left interval forces negative derivative. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Filter Topology

theorem scalarFirstZeroDerivativeNegative (f g fp gp : ℝ → ℝ) (T : ℝ)
    (hT : 0<T) (hgT : g T=0) (hg : ∀ t, HasDerivAt g (gp t) t)
    (hpos : ∀ t, 0<t → t<T → 0<g t)
    (hW : ∀ t, f t*gp t-fp t*g t=1) : gp T<0 := by
  have hne : gp T≠0 := by intro h; have he := hW T; rw [hgT,h,mul_zero,mul_zero,sub_zero] at he;norm_num at he
  by_contra! hn
  have hp : 0<gp T := lt_of_le_of_ne hn hne.symm
  let z := fun s : ℝ => -(gp T)⁻¹*g (T-s)
  have hz0 : z 0=0 := by simp [z,hgT]
  have hline : HasDerivAt (fun s : ℝ => T-s) (-1:ℝ) 0 := by
    simpa using (hasDerivAt_const (0:ℝ) T).sub (hasDerivAt_id (0:ℝ))
  have hd := ((show HasDerivAt g (gp T) (T-0) by simpa using hg T).comp 0 hline).const_mul (-(gp T)⁻¹)
  have hd' : HasDerivAt z 1 0 := by
    convert hd using 1
    field_simp [ne_of_gt hp]
  have hpos' := initialScalarJacobiPositive z hd' hz0
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhdsWithin_iff.mp hpos'
  let s := min (ε/2) (T/2)
  have hs : 0<s := lt_min (by positivity) (by positivity)
  have hsT : s<T := (min_le_right _ _).trans_lt (by linarith)
  have hsε : s∈Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hs]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hzs : 0<z s := he ⟨hsε,hs⟩
  have hgs := hpos (T-s) (sub_pos.mpr hsT) (sub_lt_self T hs)
  have hneg : z s<0 := mul_neg_of_neg_of_pos (neg_neg_of_pos (inv_pos.mpr hp)) hgs
  linarith

theorem actualSU2FirstScalarFundamental (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hflag : ScalarFlag 3 F)
    (γ : ℝ → Vec (QIndex 1)) (hγ : UnitGeodesic 3 F γ)
    (hγ0 : γ 0=baseX (by decide : 1≤1)) (n u : Vec (Fin 3))
    (hu : dot u u=1) (hnu : dot n u=0)
    (hN0 : roundUnitMomentum F (γ 0) (deriv γ 0)=su2BodyRightLinear (γ 0) n)
    (T : ℝ) (hT : FirstConjugateAt 3 F γ T) :
    ∃ κ f fp g gp : ℝ → ℝ,
      ContDiff ℝ ∞ κ ∧ f 0=1 ∧ fp 0=0 ∧ g 0=0 ∧ gp 0=1 ∧
      g T=0 ∧ gp T<0 ∧ (∀ t, 0<t → t<T → 0<g t) ∧
      (∀ t, HasDerivAt f (fp t) t) ∧ (∀ t, HasDerivAt fp (-κ t*f t) t) ∧
      (∀ t, HasDerivAt g (gp t) t) ∧ (∀ t, HasDerivAt gp (-κ t*g t) t) ∧
      (∀ t, f t*gp t-fp t*g t=1) ∧
      ∀ C : SphereChart (QIndex 1) 3, ∀ t, γ t∈C.X '' C.U →
        let q := fun r => C.Y (γ r)
        let v := deriv q
        let L := chartEnergy F C
        ∀ w, bilinear (gMatrix L (q t) (v t)) (v t) w=0 →
          matrixAct (curvatureMatrix L (q t) (v t)) w=κ t • w := by
  obtain ⟨κ,f,fp,g,gp,hκs,hf0,hfp0,hg0,hgp0,hf,hfp,hg,hgp,hW,hκ⟩ :=
    actualSU2ScalarCurvatureFundamental F hF hflag γ hγ hγ0 n u hu hnu hN0
  let J := fun t => su2MovingKilling u (γ t)
  have hJ : NormalJacobi 3 F γ J :=
    actualSU2NormalKilling F hF hflag.1 γ hγ hγ0 n u hu hnu hN0
  have hJ0 : J 0≠0 := by
    intro h
    have he := actualSU2KillingUnit (γ 0) (hγ.2.1 0).1 u hu
    change dot (J 0) (J 0)=1 at he
    rw [h] at he
    simp [dot] at he
  have hiff := actualScalarConjugateIff F γ J hγ hJ hflag.1 hJ0 κ f fp g gp hκs hκ
    hf0 hfp0 hg0 hgp0 hf hfp hg hgp hW
  have hgT := (hiff T).mp hT.2.1
  have hno : ∀ t, 0<t → t<T → g t≠0 := fun t ht ht' hz => hT.2.2 t ht ht' ((hiff t).mpr hz)
  have hpos := scalarFirstZeroPositive g gp T hT.1 hg0 hgp0 hg hno
  have hgpT := scalarFirstZeroDerivativeNegative f g fp gp T hT.1 hgT hg hpos hW
  exact ⟨κ,f,fp,g,gp,hκs,hf0,hfp0,hg0,hgp0,hgT,hgpT,hpos,hf,hfp,hg,hgp,hW,hκ⟩

end
end HomogeneousRanders
