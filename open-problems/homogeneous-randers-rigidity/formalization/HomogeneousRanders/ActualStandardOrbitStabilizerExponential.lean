import HomogeneousRanders.ActualStandardOrbitRankOpen
import HomogeneousRanders.ActualSmoothAmbientFlowFamily
import HomogeneousRanders.ActualSphereActionConnectedReduction

/-! The actual matrix exponential of a linear generator
annihilating a vector fixes the vector. This identifies the
kernel directions of the standard orbit derivative with genuine
stabilizer one-parameter curves, using ordinary linear ODE
uniqueness. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V] [FiniteDimensional ℝ V]

set_option linter.unusedSectionVars false in
theorem actualLinearExpApplyDerivative (A : V→L[ℝ]V) (x : V) (t : ℝ) :
    HasDerivAt (fun s=>NormedSpace.exp ℝ (s • A) x)
      (A (NormedSpace.exp ℝ (t • A) x)) t := by
  have hd := hasDerivAt_exp_smul_const' A t
  have h := (ContinuousLinearMap.apply ℝ V x).hasFDerivAt.comp_hasDerivAt t hd
  simpa [ContinuousLinearMap.mul_apply] using h

theorem actualLinearExpFixesKernel (A : V→L[ℝ]V) (x : V) (h : A x=0) (t : ℝ) :
    NormedSpace.exp ℝ (t • A) x=x := by
  exact globalLipschitzODEUnique A ‖A‖₊ A.lipschitz
    (fun s=>NormedSpace.exp ℝ (s • A) x) (fun _=>x)
    (fun s=>actualLinearExpApplyDerivative A x s)
    (fun s=>by rw [h];exact hasDerivAt_const s x)
    (by simp [NormedSpace.exp_zero]) t

end
end HomogeneousRanders
