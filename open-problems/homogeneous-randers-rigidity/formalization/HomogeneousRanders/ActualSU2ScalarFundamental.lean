import HomogeneousRanders.ActualGlobalScalarCurvature
import HomogeneousRanders.ActualSU2MovingGram
import HomogeneousRanders.GlobalScalarJacobiSolution

/-! Register the global scalar Jacobi pair to the original SU2
geodesic and true nonzero normal Killing field. The coefficient
is the actual chart-independent curvature, not independently
supplied positive or scalar data. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open scoped ContDiff

theorem actualSU2KillingUnit (x : Vec (QIndex 1)) (hx : OnSphere x)
    (u : Vec (Fin 3)) (hu : dot u u=1) :
    dot (su2MovingKilling u x) (su2MovingKilling u x)=1 := by
  rw [←getQ1Norm]
  unfold su2MovingKilling
  rw [su2LeftKillingFieldActual,Q4.sqNormMul,imag3Norm,hu,getQ1Norm,show dot x x=1 from hx]
  norm_num

theorem actualSU2ScalarCurvatureFundamental (F : SphereMetric (QIndex 1))
    (hF : SpInvariant F) (hflag : ScalarFlag 3 F)
    (γ : ℝ → Vec (QIndex 1)) (hγ : UnitGeodesic 3 F γ)
    (hγ0 : γ 0=baseX (by decide : 1≤1)) (n u : Vec (Fin 3))
    (hu : dot u u=1) (hnu : dot n u=0)
    (hN0 : roundUnitMomentum F (γ 0) (deriv γ 0)=su2BodyRightLinear (γ 0) n) :
    ∃ κ f fp g gp : ℝ → ℝ,
      ContDiff ℝ ∞ κ ∧ f 0=1 ∧ fp 0=0 ∧ g 0=0 ∧ gp 0=1 ∧
      (∀ t, HasDerivAt f (fp t) t) ∧ (∀ t, HasDerivAt fp (-κ t*f t) t) ∧
      (∀ t, HasDerivAt g (gp t) t) ∧ (∀ t, HasDerivAt gp (-κ t*g t) t) ∧
      (∀ t, f t*gp t-fp t*g t=1) ∧
      ∀ C : SphereChart (QIndex 1) 3, ∀ t, γ t∈C.X '' C.U →
        let q := fun r => C.Y (γ r)
        let v := deriv q
        let L := chartEnergy F C
        ∀ w, bilinear (gMatrix L (q t) (v t)) (v t) w=0 →
          matrixAct (curvatureMatrix L (q t) (v t)) w=κ t • w := by
  let J := fun t => su2MovingKilling u (γ t)
  have hJ : NormalJacobi 3 F γ J :=
    actualSU2NormalKilling F hF hflag.1 γ hγ hγ0 n u hu hnu hN0
  have hne : ∀ t, J t≠0 := by
    intro t h
    have he := actualSU2KillingUnit (γ t) (hγ.2.1 t).1 u hu
    change dot (J t) (J t)=1 at he
    rw [h] at he
    simp [dot] at he
  let κ := actualGlobalScalarAlongField F γ J hγ hflag
  have hκ : ContDiff ℝ ∞ κ := actualGlobalScalarAlongFieldSmooth F γ J hγ hJ hflag hne
  obtain ⟨f,fp,g,gp,hf0,hfp0,hg0,hgp0,hf,hfp,hg,hgp,hW⟩ :=
    actualGlobalScalarJacobiFundamentalPair κ hκ.continuous
  refine ⟨κ,f,fp,g,gp,hκ,hf0,hfp0,hg0,hgp0,hf,hfp,hg,hgp,hW,?_⟩
  intro C t ht
  dsimp only
  intro w hw
  unfold κ
  rw [actualGlobalScalarAlongFieldSpec F C γ J hγ hJ hflag t ht (hne t)]
  exact actualChartCurvatureAlongFieldSpec F C γ J hγ hJ hflag t ht (hne t) w hw

end
end HomogeneousRanders
