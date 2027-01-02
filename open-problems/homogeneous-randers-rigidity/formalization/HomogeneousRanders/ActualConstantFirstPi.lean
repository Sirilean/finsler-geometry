import HomogeneousRanders.ActualCommonFirstTimeGoal
import HomogeneousRanders.ActualConstantMixedSpeed

/-! In constant unit flag curvature the actual scalar equations
are exactly the unit sine/cosine equations. This identifies the
first positive conjugate time as pi even in dimension two. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology Set

theorem actualConstantFirstConjugatePi {ι : Type*} [Fintype ι] {n : ℕ}
    (hn : 2≤n) (F : SphereMetric ι) (hK : ConstantFlag n F 1)
    (γ : ℝ→Vec ι) (hγ : UnitGeodesic n F γ) :
    FirstConjugateAt n F γ Real.pi := by
  have hκ : ∀ C : SphereChart ι n, ∀ t, γ t∈C.X '' C.U →
      let q := fun r=>C.Y (γ r)
      let v := deriv q
      let L := chartEnergy F C
      ∀ u,bilinear (gMatrix L (q t) (v t)) (v t) u=0 →
        matrixAct (curvatureMatrix L (q t) (v t)) u=(fun _ : ℝ=>(1:ℝ)) t • u :=
    fun C t ht u hu=>actualUnitFlagNormalOperator F C γ hγ 1 hK t ht u hu
  obtain ⟨J,hJ,hJn⟩ := actualNormalJacobiNonzeroAtAnyTime F hK.1 hn γ hγ 0
  have hiff := actualScalarConjugateIff F γ J hγ hJ hK.1 hJn (fun _=>1)
    Real.cos (fun t=> -Real.sin t) Real.sin Real.cos contDiff_const
    hκ Real.cos_zero (by simp) Real.sin_zero Real.cos_zero Real.hasDerivAt_cos
    (fun t=>by simpa using (Real.hasDerivAt_sin t).neg)
    Real.hasDerivAt_sin (fun t=>by simpa using Real.hasDerivAt_cos t)
    (fun t=>by linarith [Real.sin_sq_add_cos_sq t])
  refine ⟨Real.pi_pos,(hiff Real.pi).mpr Real.sin_pi,?_⟩
  intro t ht htπ h
  exact (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi ht htπ)) ((hiff t).mp h)

end
end HomogeneousRanders
