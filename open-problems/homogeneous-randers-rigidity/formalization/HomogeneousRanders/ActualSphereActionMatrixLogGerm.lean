import HomogeneousRanders.ActualSphereActionCompactFaithfulRepresentation
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Real Banach algebra local logarithm obtained by the actual
inverse function theorem at zero. In v4.24 the exponential is
analytic even in noncommutative Banach algebras. Its derivative
at zero is the identity. We do not use an unformalized matrix
logarithm or the Baker--Campbell--Hausdorff theorem. -/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff

variable {A:Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem actualMatrixExp_smooth:ContDiff ℝ ∞ (NormedSpace.exp ℝ:A→A):=
  contDiff_iff_contDiffAt.mpr fun x=>(NormedSpace.exp_analytic x).contDiffAt

def actualMatrixExpLocalHomeomorph:OpenPartialHomeomorph A A:=by
  let h:ContDiffAt ℝ ∞ (NormedSpace.exp ℝ:A→A) 0:=actualMatrixExp_smooth.contDiffAt
  have hd:HasFDerivAt (NormedSpace.exp ℝ:A→A) (ContinuousLinearEquiv.refl ℝ A : A →L[ℝ] A) 0:=hasFDerivAt_exp_zero (𝕂:=ℝ) (𝔸:=A)
  exact h.toOpenPartialHomeomorph _ hd (by simp)

theorem actualMatrixExpLocalHomeomorph_coe:
    (actualMatrixExpLocalHomeomorph (A:=A):A→A)=NormedSpace.exp ℝ:=by
  let h:ContDiffAt ℝ ∞ (NormedSpace.exp ℝ:A→A) 0:=actualMatrixExp_smooth.contDiffAt
  have hd:HasFDerivAt (NormedSpace.exp ℝ:A→A) (ContinuousLinearEquiv.refl ℝ A : A →L[ℝ] A) 0:=hasFDerivAt_exp_zero (𝕂:=ℝ) (𝔸:=A)
  exact h.toOpenPartialHomeomorph_coe hd (by simp)

theorem actualMatrixExpLocalHomeomorph_zero:
    (0:A)∈(actualMatrixExpLocalHomeomorph (A:=A)).source:=by
  let h:ContDiffAt ℝ ∞ (NormedSpace.exp ℝ:A→A) 0:=actualMatrixExp_smooth.contDiffAt
  have hd:HasFDerivAt (NormedSpace.exp ℝ:A→A) (ContinuousLinearEquiv.refl ℝ A : A →L[ℝ] A) 0:=hasFDerivAt_exp_zero (𝕂:=ℝ) (𝔸:=A)
  exact h.mem_toOpenPartialHomeomorph_source hd (by simp)

def actualMatrixLogGerm:A→A:=(actualMatrixExpLocalHomeomorph (A:=A)).symm

theorem actualMatrixLogGerm_one:actualMatrixLogGerm (1:A)=0:=by
  have h:(actualMatrixExpLocalHomeomorph (A:=A)) 0=1:=by rw [actualMatrixExpLocalHomeomorph_coe,NormedSpace.exp_zero]
  rw [←h]
  exact (actualMatrixExpLocalHomeomorph (A:=A)).left_inv actualMatrixExpLocalHomeomorph_zero

theorem actualMatrixLogGerm_smoothAt:
    ContDiffAt ℝ ∞ (actualMatrixLogGerm (A:=A)) 1:=by
  let h:ContDiffAt ℝ ∞ (NormedSpace.exp ℝ:A→A) 0:=actualMatrixExp_smooth.contDiffAt
  have hd:HasFDerivAt (NormedSpace.exp ℝ:A→A) (ContinuousLinearEquiv.refl ℝ A : A →L[ℝ] A) 0:=hasFDerivAt_exp_zero (𝕂:=ℝ) (𝔸:=A)
  have H:=h.to_localInverse hd (by simp)
  rwa [NormedSpace.exp_zero] at H

theorem actualMatrixLogExp_eventually:
    (fun x:A=>actualMatrixLogGerm (NormedSpace.exp ℝ x))=ᶠ[nhds 0]id:=by
  let e:=actualMatrixExpLocalHomeomorph (A:=A)
  filter_upwards [e.open_source.mem_nhds actualMatrixExpLocalHomeomorph_zero] with x hx
  rw [←actualMatrixExpLocalHomeomorph_coe]
  exact e.left_inv hx

theorem actualMatrixExpLog_eventually:
    (fun x:A=>NormedSpace.exp ℝ (actualMatrixLogGerm x))=ᶠ[nhds 1]id:=by
  let e:=actualMatrixExpLocalHomeomorph (A:=A)
  have h:(1:A)∈e.target:=by
    have H:=e.map_source (x:=0) actualMatrixExpLocalHomeomorph_zero
    rwa [show e 0=1 by unfold e; rw [actualMatrixExpLocalHomeomorph_coe,NormedSpace.exp_zero]] at H
  filter_upwards [e.open_target.mem_nhds h] with x hx
  rw [←actualMatrixExpLocalHomeomorph_coe]
  exact e.right_inv hx

theorem actualMatrixLogGerm_derivative:
    HasFDerivAt (actualMatrixLogGerm (A:=A)) (ContinuousLinearMap.id ℝ A) 1:=by
  have hd:HasFDerivAt (NormedSpace.exp ℝ:A→A) (ContinuousLinearMap.id ℝ A) 0:=hasFDerivAt_exp_zero
  have hi:=((actualMatrixLogGerm_smoothAt (A:=A)).differentiableAt (by simp)).hasFDerivAt
  have hi0 := hi
  rw [←show NormedSpace.exp ℝ (0:A) = 1 from NormedSpace.exp_zero] at hi0
  have h := hi0.comp (0:A) hd
  rw [NormedSpace.exp_zero,ContinuousLinearMap.comp_id] at h
  have he:=h.congr_of_eventuallyEq actualMatrixLogExp_eventually.symm
  have hEq:=he.unique (hasFDerivAt_id (𝕜:=ℝ) (0:A))
  rwa [hEq] at hi

end
end HomogeneousRanders
