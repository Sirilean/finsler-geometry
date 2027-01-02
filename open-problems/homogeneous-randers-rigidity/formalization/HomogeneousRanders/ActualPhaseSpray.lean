import HomogeneousRanders.ActualPhaseEL

/-!
# Transformed Euler--Lagrange equation gives the actual spray

The local chart g is invertible. The true transformed EL equation
therefore yields the canonical spray at the transformed state,
preparing its phase differentiation into the Jacobi equation.
-/
namespace HomogeneousRanders
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped BigOperators
open scoped ContDiff

theorem actualELImpliesCanonicalSpray {ι : Type*} [Fintype ι] {n : ℕ}
    (F : SphereMetric ι) (C : SphereChart ι n)
    (q v : ℝ → Vec (Fin n)) (t : ℝ)
    (hqt : q t∈C.U) (hvt : v t≠0)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v (deriv v t) t)
    (hEL : HasDerivAt (fun r => localMomentum (chartEnergy F C) (q r) (v r))
      (localBaseDerivative (chartEnergy F C) (q t) (v t)) t) :
    deriv v t=(-2:ℝ) • spray (chartEnergy F C) (q t) (v t) := by
  let L := chartEnergy F C
  let A := gMatrix L (q t) (v t)
  have hL := actualChartEnergyJointSmooth F C (q t) (v t) hqt hvt
  have hforce := sprayForceIdentity L (q t) (v t) (actualChartMatrixDet F C (q t) (v t) hqt hvt)
  have he : matrixAct A (deriv v t)= -elForce L (q t) (v t) := by
    funext i
    have h := chartMomentumEntryDerivative L q v t i hq hv hL
    have hELi := hEL.clm_apply (hasDerivAt_const t (localBasis i))
    have he := h.unique hELi
    rw [map_zero,add_zero] at he
    change ((∑ j, mixedXY L (q t) (v t) i j*v t j)+
      matrixAct A (deriv v t) i)=dX L (q t) (v t) i at he
    change matrixAct A (deriv v t) i= -elForce L (q t) (v t) i
    unfold elForce
    linarith
  have hInj : Function.Injective A.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr (actualChartMatrixDet F C (q t) (v t) hqt hvt)))
  exact hInj (he.trans hforce.symm)

/-- The true local phase family solves the canonical spray for
all sufficiently small phase parameters at the actual time t. -/
theorem actualPhasePreservesSprayAt {k n : ℕ}
    (F : SphereMetric (QIndex k)) (hF : SpInvariant F)
    (C : SphereChart (QIndex k) n) (e : QVec k) (he : qHerm e e=Q4.one)
    (ξ : Q4) (hξ : Q4.Imaginary ξ) (hu : Q4.sqNorm ξ=1)
    (q v : ℝ → Vec (Fin n)) (t : ℝ)
    (hqt : q t∈C.U) (hvt : v t≠0)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v ((-2:ℝ) • spray (chartEnergy F C) (q t) (v t)) t) :
    ∀ᶠ s in nhds (0:ℝ),
    let a := chartLinePhaseAction C e ξ s
    let L := chartEnergy F C
    let qs := fun r => a (q r)
    let vs := fun r => fderiv ℝ a (q r) (v r)
    HasDerivAt qs (vs t) t ∧ HasDerivAt vs ((-2:ℝ) • spray L (qs t) (vs t)) t := by
  obtain ⟨ε,hε,hprod⟩ := chartPhaseSafeProduct C e he ξ hξ hu (q t) hqt
  have hEL := actualPhasePreservesELAt F hF C e he ξ hξ hu q v t hqt hvt hq hv
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hε,hEL] with s hs hELs
  let a := chartLinePhaseAction C e ξ s
  let qs := fun r => a (q r)
  let vs := fun r => fderiv ℝ a (q r) (v r)
  have hsafe := hprod s hs (q t) (Metric.mem_ball_self hε)
  have hA := chartPhaseSmoothAt C e ξ s (q t) hsafe.1 hsafe.2
  have hnear : ∀ᶠ z in nhds (q t), qLinePhaseAct e ξ s (C.X z)∈C.X '' C.U := by
    filter_upwards [Metric.ball_mem_nhds (q t) hε] with z hz
    exact (hprod s hs z hz).2
  have hinj := chartPhaseDerivativeInjective C e he ξ hξ hu s (q t) hqt hnear
  have hqst : qs t∈C.U := chartInverseInDomain C _ hsafe.2
  have hvst : vs t≠0 := fun h => hvt (hinj (by simpa [vs] using h))
  have hqs : HasDerivAt qs (vs t) t :=
    (hA.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hq
  have hvs : DifferentiableAt ℝ vs t :=
    (((hA.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).comp t hq.differentiableAt).clm_apply hv.differentiableAt
  have h := actualELImpliesCanonicalSpray F C qs vs t hqst hvst hqs hvs.hasDerivAt hELs
  exact ⟨hqs,by simpa [h] using hvs.hasDerivAt⟩

end
end HomogeneousRanders
