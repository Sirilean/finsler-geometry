import HomogeneousRanders.AbstractActualAtlasMetricScaleFlow
import HomogeneousRanders.ActualNavigationCurvatureConverse

/-! The actual arbitrary atlas curvature matrix is positively
degree two in the slit velocity. This is the canonical spray
homogeneity and its derivatives, not a hypothesis on curvature. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
variable {d : ℕ}

theorem abstractActualBasePartialScale
    (U : Set (Vec (Fin d))) (hU : IsOpen U) (f : LocalL d) (q v : Vec (Fin d))
    (hq : q∈U) (a c : ℝ) (j : Fin d)
    (hs : ∀ p∈U,f p (a • v)=c*f p v)
    (h1 : DifferentiableAt ℝ (fun p=>f p (a • v)) q)
    (h2 : DifferentiableAt ℝ (fun p=>f p v) q) :
    dX f q (a • v) j=c*dX f q v j := by
  have he : (fun p=>c*f p v)=ᶠ[nhds q](fun p=>f p (a • v)) := by
    filter_upwards [hU.mem_nhds hq] with p hp
    exact (hs p hp).symm
  have hh := (h2.hasFDerivAt.const_mul c).congr_of_eventuallyEq he.symm
  exact congrArg (fun B : Vec (Fin d)→L[ℝ]ℝ=>B (localBasis j)) (h1.hasFDerivAt.unique hh)

universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {I : Type v}
  (A : AbstractSmoothFinslerAtlas d M I)

set_option linter.unusedSectionVars false in
theorem abstractActualSprayBaseScale
    (i₀ : I)
    (q v : Vec (Fin d)) (hq : q∈(A.chart i₀).target) (hv : v≠0) (a : ℝ) (ha : 0<a)
    (i j : Fin d) :
    dX (sprayComp (abstractAtlasEnergy A i₀) i) q (a • v) j=
      a^2*dX (sprayComp (abstractAtlasEnergy A i₀) i) q v j := by
  let f := sprayComp (abstractAtlasEnergy A i₀) i
  have h1 := (contDiffAt_pi.1 (abstractAtlasSpraySmooth A i₀ q (a • v) hq (smul_ne_zero ha.ne' hv))) i
  have h2 := (contDiffAt_pi.1 (abstractAtlasSpraySmooth A i₀ q v hq hv)) i
  exact abstractActualBasePartialScale (A.chart i₀).target (A.chart i₀).open_target f q v hq a (a^2) j
    (fun p hp=>congrFun (abstractAtlasSprayScale A i₀ p v hp hv a ha) i)
    ((ContDiffAt.fun_comp (f:=fun p : Vec (Fin d)=>(p,a • v)) (g:=Function.uncurry f) q h1 (by fun_prop)).differentiableAt (by simp))
    ((ContDiffAt.fun_comp (f:=fun p : Vec (Fin d)=>(p,v)) (g:=Function.uncurry f) q h2 (by fun_prop)).differentiableAt (by simp))

set_option linter.unusedSectionVars false in
theorem abstractActualSprayVerticalScale
    (i₀ : I)
    (q v : Vec (Fin d)) (hq : q∈(A.chart i₀).target) (hv : v≠0) (a : ℝ) (ha : 0<a)
    (i j : Fin d) :
    dY (sprayComp (abstractAtlasEnergy A i₀) i) q (a • v) j=
      a*dY (sprayComp (abstractAtlasEnergy A i₀) i) q v j := by
  let f := sprayComp (abstractAtlasEnergy A i₀) i
  have h1 := (contDiffAt_pi.1 (abstractAtlasSpraySmooth A i₀ q (a • v) hq (smul_ne_zero ha.ne' hv))) i
  have h2 := (contDiffAt_pi.1 (abstractAtlasSpraySmooth A i₀ q v hq hv)) i
  have h := actualNavigationVerticalPartialScale f q v hv a (a^2) ha j
    (fun w hw=>congrFun (abstractAtlasSprayScale A i₀ q w hq hw a ha) i)
    ((ContDiffAt.fun_comp (f:=fun w : Vec (Fin d)=>(q,w)) (g:=Function.uncurry f) (a • v) h1 (by fun_prop)).differentiableAt (by simp))
    ((ContDiffAt.fun_comp (f:=fun w : Vec (Fin d)=>(q,w)) (g:=Function.uncurry f) v h2 (by fun_prop)).differentiableAt (by simp))
  apply (mul_left_cancel₀ ha.ne')
  rw [h]
  ring

theorem abstractActualSprayMixedScale
    (i₀ : I)
    (q v : Vec (Fin d)) (hq : q∈(A.chart i₀).target) (hv : v≠0) (a : ℝ) (ha : 0<a)
    (i j k : Fin d) :
    dX (fun p w=>dY (sprayComp (abstractAtlasEnergy A i₀) i) p w j) q (a • v) k=
      a*dX (fun p w=>dY (sprayComp (abstractAtlasEnergy A i₀) i) p w j) q v k := by
  let f := sprayComp (abstractAtlasEnergy A i₀) i
  let g := fun p w=>dY f p w j
  have h1 := (contDiffAt_pi.1 (abstractAtlasSpraySmooth A i₀ q (a • v) hq (smul_ne_zero ha.ne' hv))) i
  have h2 := (contDiffAt_pi.1 (abstractAtlasSpraySmooth A i₀ q v hq hv)) i
  have h1' := localSmoothPartialY f q (a • v) h1 j
  have h2' := localSmoothPartialY f q v h2 j
  exact abstractActualBasePartialScale (A.chart i₀).target (A.chart i₀).open_target g q v hq a a k
    (fun p hp=>abstractActualSprayVerticalScale A i₀ p v hp hv a ha i j)
    ((ContDiffAt.fun_comp (f:=fun p : Vec (Fin d)=>(p,a • v)) (g:=Function.uncurry g) q h1' (by fun_prop)).differentiableAt (by simp))
    ((ContDiffAt.fun_comp (f:=fun p : Vec (Fin d)=>(p,v)) (g:=Function.uncurry g) q h2' (by fun_prop)).differentiableAt (by simp))

theorem abstractActualSpraySecondVerticalScale
    (i₀ : I)
    (q v : Vec (Fin d)) (hq : q∈(A.chart i₀).target) (hv : v≠0) (a : ℝ) (ha : 0<a)
    (i j k : Fin d) :
    dY (fun p w=>dY (sprayComp (abstractAtlasEnergy A i₀) i) p w j) q (a • v) k=
      dY (fun p w=>dY (sprayComp (abstractAtlasEnergy A i₀) i) p w j) q v k := by
  let f := sprayComp (abstractAtlasEnergy A i₀) i
  let g := fun p w=>dY f p w j
  have h1 := (contDiffAt_pi.1 (abstractAtlasSpraySmooth A i₀ q (a • v) hq (smul_ne_zero ha.ne' hv))) i
  have h2 := (contDiffAt_pi.1 (abstractAtlasSpraySmooth A i₀ q v hq hv)) i
  have h1' := localSmoothPartialY f q (a • v) h1 j
  have h2' := localSmoothPartialY f q v h2 j
  have h := actualNavigationVerticalPartialScale g q v hv a a ha k
    (fun w hw=>abstractActualSprayVerticalScale A i₀ q w hq hw a ha i j)
    ((ContDiffAt.fun_comp (f:=fun w : Vec (Fin d)=>(q,w)) (g:=Function.uncurry g) (a • v) h1' (by fun_prop)).differentiableAt (by simp))
    ((ContDiffAt.fun_comp (f:=fun w : Vec (Fin d)=>(q,w)) (g:=Function.uncurry g) v h2' (by fun_prop)).differentiableAt (by simp))
  exact mul_left_cancel₀ ha.ne' h

theorem abstractActualCurvatureVelocityScale
    (i₀ : I)
    (q v : Vec (Fin d)) (hq : q∈(A.chart i₀).target) (hv : v≠0) (a : ℝ) (ha : 0<a) :
    curvatureMatrix (abstractAtlasEnergy A i₀) q (a • v)=a^2 • curvatureMatrix (abstractAtlasEnergy A i₀) q v := by
  ext i j
  change curvatureMatrix (abstractAtlasEnergy A i₀) q (a • v) i j=
    a^2*curvatureMatrix (abstractAtlasEnergy A i₀) q v i j
  unfold curvatureMatrix
  simp only [Pi.smul_apply,smul_eq_mul,abstractActualSprayBaseScale A i₀ q v hq hv a ha,
    abstractActualSprayMixedScale A i₀ q v hq hv a ha,
    abstractActualSpraySecondVerticalScale A i₀ q v hq hv a ha,
    abstractActualSprayVerticalScale A i₀ q v hq hv a ha,
    abstractAtlasSprayScale A i₀ q v hq hv a ha]
  let L := abstractAtlasEnergy A i₀
  have h1 : (∑ k : Fin d,a*v k*(a*dX (fun p w=>dY (sprayComp L i) p w j) q v k))=
      a^2*∑ k : Fin d,v k*dX (fun p w=>dY (sprayComp L i) p w j) q v k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro k _;ring
  have h2 : (∑ k : Fin d,2*(a^2*spray L q v k)*dY (fun p w=>dY (sprayComp L i) p w j) q v k)=
      a^2*∑ k : Fin d,2*spray L q v k*dY (fun p w=>dY (sprayComp L i) p w j) q v k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro k _;ring
  have h3 : (∑ k : Fin d,(a*dY (sprayComp L i) q v k)*(a*dY (sprayComp L k) q v j))=
      a^2*∑ k : Fin d,dY (sprayComp L i) q v k*dY (sprayComp L k) q v j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro k _;ring
  rw [h1,h2,h3]
  ring

end
end HomogeneousRanders
